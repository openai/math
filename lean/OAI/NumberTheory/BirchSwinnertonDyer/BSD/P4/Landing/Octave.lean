module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Cavatina
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Bosun
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Drift

/-!
# Lane melodies
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing

open _root_.CategoryTheory CategoryTheory Limits Category
open P2 Sound Shore Depth Log

variable {R : Realization} {p : Nat.Primes}

open Keel Rec _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {X : ℤ → Shore R} (Q : ∀ i, (X i).QPilot)
  (m : ∀ i, (X i).Mobile p) (d : ℤ → ℝ)

abbrev beachSlots := fun i => (m i).slot (d i)

abbrev crystals (X : ℤ → Shore R) (s t : ℝ) := fun i => crystal (X i) s t

abbrev octave {s t : ℝ} (k : s ≤ t) :
    (keel R p).Tune (beachSlots m d) (crystals X s t) :=
  fun i => singer (Q i) k (m i) (d i)

structure Concert (dly : ℕ) (fill : Prop) : Prop where
  fair : Fair bill Q
  resonant (i) : Resonant (Q i) (m i) dly
  poly : fill → Poly bill d

variable {Q m d} {fill : Prop} {q dly : ℕ} {s t : ℝ}

namespace Concert
variable (h : Concert Q m d dly fill)
include h

lemma melodic (k : s ≤ t) (lo : 0 ≤ s) (hi : t ≤ Local.grid p q) :
    (keel R p).Melodic q dly fill (octave Q m d k) := by
  refine melodic_patch (fun i => soloPatch (m i) (d i))
    (fun u i => aboard (Q i) k u (pdepth p (d i)))
    (fun u i => coral_tie ..) (fun b u => ?_)
    (fun u i => singer_loc ..) (fun i => singer_wash _ k _ _ lo) (fun i => singer_zero _ _ _ _ lo)
    (fun _ i => (h.resonant i).every k lo hi _)
  exact (obeys R p).safe_charge (ChargeAt.safe (h.fair.board k (tight_pdepth (h.poly b) p) u))

end Concert

/-! ## Arching readings into the high part of a loom -/

variable {r : Radii} (L : Loom r X)

lemma potent_stack : L.stack.Potent := L.stack_core.potent _

abbrev ridge : Stack (Current R) := L.stack.raiseStrong (potent_stack L)

def hoot (s t : ℝ) (i : ℤ) : crystals X s t i ⟶ ((ridge L).slot t).lane i :=
  (L.raise s t i).raiseStrong ((L.charge_raise s t).potent i)

def notch (s t : ℝ) (i : ℤ) : ((ridge L).slot t).lane i ⟶ crystals X s t i :=
  (L.cut s t i).raiseStrong ((L.charge_cut s t).potent i)

lemma hoot_notch (l : r.ν ≤ s) (k : s ≤ t) (i : ℤ) :
    hoot L s t i ≫ notch L s t i = 𝟙 _ := viaForget (L.raise_cut l k i)

lemma notch_hoot (l : r.ν ≤ s) (k : s ≤ t) (i : ℤ) :
    notch L s t i ≫ hoot L s t i = peak (ridge L) s t i := by
  have e := eq_sub_iff_add_eq'.mpr (L.split l k i).total
  exact viaForget e

variable (p) in
abbrev rangeLine (t : ℝ) :=
  (keel R p).top_slots ((ridge L).slot t)

variable (p) in
lemma lash_hoot (s t : ℝ) (i : ℤ) :
    (ice p (X i) s t).Lash ((rangeLine p L t).lane i) (L.raise s t i)
      ((keel R p).rev.map (hoot L s t i)) :=
  .top (hoot ..)

variable (m d) in
def alpine (k : s ≤ t) :
    (keel R p).Tune (beachSlots m d) ((ridge L).slot t).lane :=
  fun i => (octave L.pilot m d k i).post ((keel R p).rev.map (hoot L s t i))

lemma melodic_alpine (h : Concert L.pilot m d dly fill) (k : s ≤ t)
    (lo : 0 ≤ s) (hi : t ≤ Local.grid p q) :
    (keel R p).Melodic q dly fill (alpine m d L k) :=
  (h.melodic k lo hi).post (f:=hoot L s t) ((obeys R p).safe_charge (L.charge_raise ..))

variable (m d) in
lemma lash_alpine (k : s ≤ t) (u : ℝ) (i : ℤ) (a : Caps)
    (ok : a (.finite p) ≤ -d i) :
    (coral p ((X i).Γ u a)).Lash ((rangeLine p L t).lane i)
      (glance (L.pilot i) ⟨s,t⟩ u a ≫ L.raise s t i)
      ((m i).chord u ok ≫ (alpine m d L k i).app u) := by
  rw [glance_eq _ k]
  exact ((lash_step (L.pilot i) k (m i) u ok).comp (lash_hoot ..)).congr rfl
    (assoc ..)

/-! ## Calling through an aim -/

open Subobject Ripple

variable {Y : ℤ → Shore R} (f : ∀ i, Y i ⟶ X i) (μ : ∀ i, (Y i).Mobile p)
  (δ : ℤ → ℝ)

variable (p d fill) in
structure Call : Prop where
  cut (s : ℝ) : ∃ t, ∀ i, (f i).Reaches s t
  allows (i) : (f i).Allows p (δ i) (d i)
  deep : fill → ∀ i (z : ℝ), 0 ≤ z → (f i).Allows p (δ i + z) (d i + z)

namespace Call

open Splice

variable {f δ} (h : Call p d fill f δ)
include h

variable (m)

lemma flows (u : ℝ) :
    ∃ v, ∀ i,
      Flows (beachSlots μ δ i) (beachSlots m d i) ((reefswell R p p).map (f i)) u v ∧
      (fill → ∀ z : ℝ, 0 ≤ z → MapsTo ((reefswell R p p).map (f i))
        ((beachSlots μ δ i).U u z) ((beachSlots m d i).U v z)) := by
  obtain ⟨v,g⟩ := h.cut u
  refine ⟨v, fun i => ⟨⟨(μ i).move _ (g i) (h.allows i), fun w => ?_⟩,fun hit z hz => ?_⟩⟩
  · obtain ⟨k,hk⟩ := (f i).high p (depth p (d i) w)
    obtain ⟨n,hn⟩ := depth_tail p (δ i) k
    exact ⟨n,(μ i).move_depth _ (g i) (hk.mono hn le_rfl)⟩
  · exact (μ i).move_depth _ (g i) (h.deep hit i _ (by positivity))

lemma paths (i : ℤ) : Paths (beachSlots μ δ i) (beachSlots m d i)
    ((reefswell R p p).map (f i)) := by
  intro u
  obtain ⟨v,k⟩ := h.flows m μ u
  exact ⟨v,(k i).1.base⟩

variable (Q) in
def shout (k : s ≤ t) : (keel R p).Tune (beachSlots μ δ) (crystals X s t) :=
  fun i => (octave Q m d k i).pre (h.paths m μ i)

lemma melodic (g : Concert Q m d dly fill) (k : s ≤ t) (lo : 0 ≤ s)
    (hi : t ≤ Local.grid p q) :
    (keel R p).Melodic (q+1) dly fill (h.shout Q m μ k) :=
  (g.melodic k lo hi).pre_depth (h.flows m μ)

variable (Q) in
lemma lash (k : s ≤ t) (i : ℤ) (u : ℝ) (a : Caps)
    (ok : a (.finite p) ≤ -δ i) :
    (coral p ((Y i).Γ u a)).Lash (ice p (X i) s t)
      (shot (f i) (Q i) ⟨s,t⟩ u a)
      ((μ i).chord u ok ≫ (h.shout Q m μ k i).app u) := by
  obtain ⟨v,c⟩ := h.cut u
  have g := (μ i).move (m i) (c i) (h.allows i)
  obtain ⟨b₀,hb⟩ := (f i).spends a
  classical
  let b := Finsupp.update b₀ (.finite p) (-d i)
  have ok' : b (.finite p) ≤ -d i := by simp [b,Finsupp.update_apply]
  have e : (f i).Spends a b := by
    intro q
    by_cases ne : q=p
    · subst q; simpa [b,Finsupp.update_apply] using (h.allows i).mono (show _ ≤ -a (.finite p) by linarith) le_rfl
    · simpa [b,Finsupp.update_apply, ne, Ne.symm ne] using hb q
  have pay : (f i).Pays u a v b := ⟨c i,e⟩
  rw [shot_eq pay, glance_eq _ k, shout, pre_app _ _ g, ← assoc,
    Mobile.chord_map _ _ pay _ ok ok', assoc]
  exact (coral_map p pay.sectionMap).comp (lash_step _ k _ v ok')

end Call

/-- The ray can **always** call at a suitable output baseline.
With growth hypotheses use poly depths and transport with no loss of excess. -/
lemma can_call (g : Drift bill f) (p : Nat.Primes)
    (hc : fill → Poly bill δ ∧
      ∃ a b : ℤ → ℝ, Poly bill a ∧ Poly bill b ∧
      ∀ i z, 0 ≤ z → (f i).Allows p (a i + z) (b i + z)) :
    ∃ d, Call p d fill f δ ∧ (fill → Poly bill d) := by
  by_cases h : fill
  swap
  · choose d ok using fun i => (f i).low p (δ i)
    exact ⟨_,⟨g.cut,ok,fun h' => (h h').elim⟩,fun h' => (h h').elim⟩
  obtain ⟨pd,a,b,pa,pb,deep⟩ := hc h
  obtain ⟨c,t,pays⟩ := g.tidy.lift (tight_pdepth pd p)
  let y := fun i => -c i (.finite p)
  have py : Poly bill y := (t.eval _).neg
  let d := fun i => min (y i) (b i) - |a i - δ i|
  have all (i : ℤ) (z : ℝ) (hz : 0 ≤ z) :
      (f i).Allows p (δ i + z) (d i + z) := by
    dsimp only [d]
    rcases le_total (a i) (δ i + z) with l | l
    · exact (deep i (δ i + z - a i) (by linarith)).mono (by linarith)
        (by linarith [min_le_right (y i) (b i), le_abs_self (a i - δ i)])
    have w : (f i).Allows p (δ i) (y i) := by simpa [y] using pays i p
    exact w.mono (by linarith)
      (by linarith [min_le_left (y i) (b i), le_abs_self (a i - δ i)])
  exact ⟨d,⟨g.cut,fun i => by simpa using all i 0 le_rfl,fun _ => all⟩,
    fun _ => (py.min pb).sub (pa.sub pd).abs⟩


lemma forget_slide (s t : ℝ) (i : ℤ) :
    (weakens R).map ((ridge L).slide s t i) = L.stack.slide s t i :=
  L.stack.forget_slide ..

lemma forget_peak (l : r.ν ≤ s) (k : s ≤ t) (i : ℤ) :
    (weakens R).map (peak (ridge L) s t i) = L.cut s t i ≫ L.raise s t i :=
  (congrArg (weakens R).map (notch_hoot L l k i)).symm

lemma forget_crest (l : r.ν ≤ s) (k : s ≤ t) (i : ℤ) :
    (weakens R).map (crest (ridge L) s t i) = L.take s t i ≫ L.add s t i := by
  rw [crest_eq,Functor.map_sub,(weakens R).map_id,Functor.map_comp,
    forget_slide,forget_slide]
  exact (eq_sub_iff_add_eq'.mpr (L.split_term l k i).total).symm

abbrev seaway (p : Nat.Primes) (X : ℤ → Shore R) (u : ℝ) (a : Profile) :=
  reefSlots p (fun n => (X n).Γ u (a n))

lemma lash_see (u : ℝ) (a : Profile) (k : s ≤ t)
    (ok : ∀ n, a n (.finite p) ≤ -d n) (i : ℤ) :
    ((seaway p X u a).term i).Lash ((rangeLine p L t).term i)
      (L.see s t u a i ≫ L.add s t i)
      ((seaway p X u a).A.dia (rangeLine p L t).A
        (fun n => (m n).chord u (ok n) ≫ (alpine m d L k n).app u) i) := by
  rw [Loom.see,Loom.add,Slots.dia_dia]
  exact (seaway p X u a).dia (rangeLine p L t)
    (fun n => lash_alpine m d L k u n (a n) (ok n)) i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing
