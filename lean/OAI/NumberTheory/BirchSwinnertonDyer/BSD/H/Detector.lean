module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Output


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.H

variable {ι κ K L M D E : Type}

/-! ### Centered attachment of temperature-dependent observations -/

namespace Zoom

variable [CommMonoidWithZero K]

/-- Attach an observation centered on the symbol `s` at `c`. -/
def play (z : Zoom ι) (c : ι → Base) (s : L → D) :
    Reel Temp K D →* Reel ι K L :=
  (Reel.attach c s).comp (Reel.reindex z.t)

variable (z : Zoom ι) (c : ι → Base) (s : L → D)

lemma play_def (X : Reel Temp K D) :
    z.play c s X = Reel.attach c s (Reel.reindex z.t X) :=
  rfl

@[simp] lemma play_apply (X : Reel Temp K D) (i : ι) :
    z.play c s X i =
      Factor.map (Space.map (· + c i)) (Factor.pull s (X (z.t i))) :=
  rfl

@[simp] lemma play_pull (f : D → E) (X : Reel Temp K E) :
    z.play c s (Reel.pull f X) = z.play c (fun l => f (s l)) X := by
  simp [play_def, Reel.attach_def]

@[simp] lemma play_attach (d : Temp → Base) (f : D → E) (X : Reel Temp K E) :
    z.play c s (Reel.attach d f X) = z.play ((fun i => d (z.t i)) + c) (fun l => f (s l)) X := by
  simp [play_def, Reel.attach_def, Reel.pull_shift]

@[simp] lemma play_shift (d : Temp → Base) (X : Reel Temp K D) :
    z.play c s (Reel.shift d X) = z.play ((fun i => d (z.t i)) + c) s X := by
  simpa using play_attach z c s d id X

lemma play_zero (X : Reel Temp K D) :
    z.play 0 s X = Reel.pull s (Reel.reindex z.t X) := by
  simp [play_def]

lemma play_id (X : Reel Temp K L) :
    z.play c id X = Reel.shift c (Reel.reindex z.t X) := by
  simp [play_def]

lemma play_id_zero (X : Reel Temp K L) :
    z.play 0 id X = Reel.reindex z.t X := by
  simp [play_def]

@[simp] lemma play_record (d : Temp → Base) (f : D → E) :
    z.play c s (K := K) (Reel.record (locs d) f) =
      Reel.record (locs ((fun i => d (z.t i)) + c)) (fun l => f (s l)) :=
  Reel.attach_record_locs s c f (fun i => d (z.t i))

@[simp] lemma play_record_zero (f : D → E) :
    z.play c s (K := K) (Reel.record 0 f) = Reel.record (locs c) (fun l => f (s l)) :=
  Reel.attach_record_zero s c f

end Zoom

/-! ### Gazes -/

variable [NontriviallyNormedField K]

/-- A condition on the listening interface. As `MicTest` with an explicit
argument to easily form conjunctions etc. -/
abbrev Gaze (K D : Type) [NontriviallyNormedField K] :=
  (A : BandAlg K) → Listener D A → Prop

namespace Gaze

lemma ext {P Q : Gaze K D}
    (h : ∀ {A : BandAlg K} (m : Listener D A), P A m ↔ Q A m) :
    P = Q :=
  funext fun _ => funext fun m => propext (h m)

variable {A : BandAlg K} (m : Listener D A)

@[simp] lemma top : (⊤ : Gaze K D) A m := trivial

@[simp] lemma inf (P Q : Gaze K D) :
    (P ⊓ Q) A m ↔ P A m ∧ Q A m := Iff.rfl

@[simp] lemma iInf {I : Sort*} (P : I → Gaze K D) :
    (⨅ i, P i) A m ↔ ∀ i, P i A m := by simp

def pull (P : Gaze K D) (f : E → D) : Gaze K E :=
  fun _ l => P _ (l.comp f)

@[simp] lemma pull_apply (P : Gaze K E) (f : D → E) :
    P.pull f A m ↔ P A (m.comp f) := Iff.rfl

@[simp] lemma pull_id (P : Gaze K D) : P.pull id = P := rfl

@[simp] lemma pull_pull (P : Gaze K D) (f : E → D) (g : L → E) :
    (P.pull f).pull g = P.pull (fun l => f (g l)) := rfl

@[simp] lemma top_pull (f : E → D) : pull (K := K) ⊤ f = ⊤ := rfl

@[simp] lemma inf_pull (P Q : Gaze K D) (f : E → D) :
    pull (P ⊓ Q) f = P.pull f ⊓ Q.pull f := rfl

@[simp] lemma iInf_pull {I : Sort*} (P : I → Gaze K D) (f : E → D) :
    pull (⨅ i, P i) f = ⨅ i, (P i).pull f := by
  apply ext; simp

def Persistent (P : Gaze K D) : Prop :=
  ∀ ⦃A B : BandAlg K⦄ ⦃a : Listener D A⦄ ⦃b : Listener D B⦄,
    b.Refines a → P A a → P B b

namespace Persistent

variable {P Q : Gaze K D}

lemma top : Persistent (K := K) (D := D) ⊤ := by
  intro _ _ _ _ _ _
  trivial

lemma inf (h : P.Persistent) (g : Q.Persistent) : Persistent (P ⊓ Q) :=
  fun _ _ _ _ r a => ⟨h r a.1,g r a.2⟩

lemma iInf {I : Sort*} {P : I → Gaze K D} (h : ∀ i, (P i).Persistent) :
    Persistent (⨅ i, P i) := by
  intro _ _ _ _ r
  rw [Gaze.iInf, Gaze.iInf]
  exact fun a i => h i r (a i)

lemma of_closed (h : ClosedTest (fun m => P _ m)) : P.Persistent :=
  fun _ _ _ _ r => r.test h

lemma pull (h : P.Persistent) (f : E → D) : (P.pull f).Persistent :=
  fun _ _ _ _ r => h (r.comp _)

lemma extend [IsUltrametricDist K] [CompleteSpace K] [Finite L] [Nonempty L]
    {z : Zoom ι} {F G : Reel ι K L} {c : ι → Base} {s : L → D}
    (h : P.Persistent) (fl : z.Live F) (gl : z.Live G)
    (sh : z.Holds F (locs c) s) (dvd : ∀ᶠ i in z.ul, F i ∣ G i) :
    P _ (z.mic F c s) → P _ (z.mic G c s) :=
  h (fl.refines_dvd gl sh dvd)

end Persistent
end Gaze

/-! ### Detectors -/

variable [IsUltrametricDist K] [CompleteSpace K]

/-- An observation with known spectral effect and a criterion for adding it
at zero cost. Normalizations included.

Enforcement is after arbitrary extensions, absorbed in F.
All windows can be refined and the Detector still applies. -/
structure Detector (P : Gaze K D) (X : Reel Temp K D) : Prop where
  persistent : P.Persistent
  enforce {ι L : Type} [Finite L] [Nonempty L]
    {z : Zoom ι} {F : Reel ι K L} {c : ι → Base} {s : L → D}
    (live : z.Live F) (held : z.Holds F (locs c) s)
    (dvd : ∀ᶠ i in z.ul, z.play c s X i ∣ F i) :
    P _ (z.mic F c s)
  safe {ι L : Type} [Finite L] [Nonempty L]
    {l : Lens ι K} {F : Reel ι K L} {c : ι → Base} {s : L → D}
    (good : l.Good F) (held : l.Holds F (locs c) s) :
    l.Good (F * l.play c s X) ∧ l.press F ≤ l.press (F * l.play c s X)
  free {ι L : Type} [Finite L] [Nonempty L]
    {l : Lens ι K} {F : Reel ι K L} {c : ι → Base} {s : L → D}
    (good : l.Good F) (held : l.Holds F (locs c) s)
    (ok : P _ (l.mic F c s)) :
    l.press (F * l.play c s X) ≤ l.press F

namespace Detector

variable {P Q : Gaze K D} {X Y : Reel Temp K D}

lemma one : Detector (K := K) (D := D) ⊤ 1 where
  persistent := .top
  enforce _ _ _ := trivial
  safe good _ := by simp [good]
  free _ _ _ := by simp

lemma congr (h : Detector P X)
    (e : ∀ {A : BandAlg K} (m : Listener D A), P A m ↔ Q A m) :
    Detector Q X :=
  Gaze.ext e ▸ h

lemma mul (h : Detector P X) (g : Detector Q Y) :
    Detector (P ⊓ Q) (X * Y) where
  persistent := h.persistent.inf g.persistent
  enforce live held dvd := by
    rw [map_mul] at dvd
    exact ⟨h.enforce live held (dvd.mono fun _ d => dvd_of_mul_right_dvd d),
      g.enforce live held (dvd.mono fun _ d => dvd_of_mul_left_dvd d)⟩
  safe good held := by
    rw [map_mul, ← mul_assoc]
    have t := h.safe good held
    have u := g.safe t.1 (held.mul _)
    exact ⟨u.1, t.2.trans u.2⟩
  free good held ok := by
    rw [map_mul, ← mul_assoc]
    have t := (h.safe good held).1
    exact (g.free t (held.mul _) (g.persistent.extend good.live t.live held
      (.of_forall fun _ => dvd_mul_right ..) ok.2)).trans (h.free good held ok.1)

lemma pull (h : Detector P X) (f : E → D) :
    Detector (P.pull f) (Reel.pull f X) where
  persistent := h.persistent.pull f
  enforce live held dvd := h.enforce live (held.comp f) (by simpa using dvd)
  safe good held := by simpa using h.safe good (held.comp f)
  free good held ok := by simpa using h.free good (held.comp f) ok

lemma prod {I : Type*} (s : Finset I) {P : I → Gaze K D} {X : I → Reel Temp K D}
    (h : ∀ i ∈ s, Detector (P i) (X i)) :
    Detector (⨅ i ∈ s, P i) (∏ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one (K := K) (D := D)
  | insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert ha]
    refine (h.1.mul (ih h.2)).congr fun m => ?_
    simp only [Gaze.inf, Gaze.iInf, Finset.forall_mem_insert]

lemma prod_univ {I : Type*} [Fintype I] {P : I → Gaze K D} {X : I → Reel Temp K D}
    (h : ∀ i, Detector (P i) (X i)) :
    Detector (⨅ i, P i) (∏ i, X i) := by
  simpa using prod Finset.univ fun i _ => h i

variable [Finite L] [Nonempty L]
  {l : Lens ι K} {F : Reel ι K L} {c : ι → Base} {s : L → D}

lemma good (h : Detector P X)
    (hF : l.Good F) (held : l.Holds F (locs c) s) :
    l.Good (F * l.play c s X) :=
  (h.safe hF held).1

lemma enforces (h : Detector P X)
    (hF : l.Good F) (held : l.Holds F (locs c) s) :
    P _ (l.mic (F * l.play c s X) c s) :=
  h.enforce (h.good hF held).live (held.mul _) (.of_forall fun _ => dvd_mul_left ..)

lemma press_le (h : Detector P X) (g : Detector Q Y) (le : Q ≤ P)
    (hF : l.Good F) (held : l.Holds F (locs c) s) :
    l.press (F * l.play c s X) ≤ l.press (F * l.play c s Y) := by
  refine (g.safe (h.good hF held) (held.mul _)).2.trans ?_
  rw [mul_right_comm]
  exact h.free (g.good hF held) (held.mul _) (le _ _ (g.enforces hF held))

lemma press_eq (h : Detector P X) (g : Detector P Y)
    (hF : l.Good F) (held : l.Holds F (locs c) s) :
    l.press (F * l.play c s X) = l.press (F * l.play c s Y) :=
  (h.press_le g le_rfl hF held).antisymm (g.press_le h le_rfl hF held)

end Detector

lemma detector_record_zero (s : D → E) :
    Detector (K := K) ⊤ (Reel.record 0 s) where
  persistent := .top
  enforce _ _ _ := trivial
  safe good held := by
    rw [Zoom.play_record_zero]
    have e := (held.comp s).mul_record
    exact ⟨good.congr e.symm, (Lens.press_congr e.symm).le⟩
  free _ held _ := by
    rw [Zoom.play_record_zero]
    exact (Lens.press_congr (held.comp s).mul_record).le

lemma Detector.add_record {P : Gaze K D} {X : Reel Temp K D}
    (h : Detector P X) (s : D → E) :
    Detector P (Reel.record 0 s * X) := by
  simpa using (detector_record_zero s).mul h

end BSD.H

end OAI.NumberTheory.BirchSwinnertonDyer
