module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Space.WindowOps

/-! Ring actions on windows (integral part). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

namespace Space

variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}
variable {d : T}
variable {a b : Cut T} {ps qs : List (Cut T)} {m n : ℕ}
variable {R S : Type*} [Semiring R] [Semiring S]

/-- Exact duration of a degree-zero operator: it is a shift times a unit of
the compensating degree. -/
def Map.HasDuration (f : Map X X) (b : Cut T) : Prop :=
  ∃ g : Map X X, Bijective g ∧ g.Degree (-b : T) ∧ f = X.shift b * g

/-- Ring action on windows along a cut. -/
structure WAct (X : Space C T) (a : Cut T) (R : Type*) [Semiring R] where
  act : R →+* X.WOp a
  degree (r) : (act r).Degree 0

namespace WAct

variable (w : WAct X a R)

@[ext] theorem ext {w v : WAct X a R} (h : ∀ r, w.act r = v.act r) : w = v := by
  cases w; cases v; congr; exact RingHom.ext h

/-- Duration of the action of a particular scalar. -/
def Duration (r : R) (b : Cut T) : Prop := (w.act r).HasDuration b

/-- Restrict scalars. -/
def comp (φ : S →+* R) : WAct X a S :=
  ⟨w.act.comp φ, fun _ => w.degree _⟩

@[simp] theorem comp_act (φ : S →+* R) (s) : (w.comp φ).act s = w.act (φ s) := rfl

/-- Action mod a multiple of the cut. -/
def atN (n : ℕ) : R →+* Map (X.slot [n • a]) (X.slot [n • a]) :=
  (X.opEv a n).comp w.act

theorem degree_atN (n r) : (w.atN n r).Degree 0 := degree_opEv (w.degree r) n

theorem ev_act (r n x) :
    X.ev a n (w.act r x) = w.atN n r (X.ev a n x) := (opEv_ev ..).symm

theorem res_atN (h : m ≤ n) (r x) :
    X.res (.nsmul a h) (w.atN n r x) = w.atN m r (X.res (.nsmul a h) x) :=
  (opEv_res (w.act r) h x).symm

theorem ext_atN {w v : WAct X a R} (h : ∀ n r, w.atN n r = v.atN n r) : w = v :=
  ext fun r => opEv_ext fun n => h n r

section Of

variable (ρ : ∀ n : ℕ, R →+* Map (X.slot [n • a]) (X.slot [n • a]))
    (hd : ∀ n r, (ρ n r).Degree 0)
    (h : ∀ ⦃m n⦄ (hmn : m ≤ n) r x,
      X.res (.nsmul a hmn) (ρ n r x) = ρ m r (X.res (.nsmul a hmn) x))

/-- Build from finite levels. -/
def of : WAct X a R where
  act :=
    { toFun := fun r => opMk (fun n => ρ n r) (fun _ _ hmn => h hmn r)
      map_zero' := by apply opEv_ext; simp
      map_add' := by intros; apply opEv_ext; simp
      map_one' := by apply opEv_ext; simp
      map_mul' := by intros; apply opEv_ext; simp }
  degree r := degree_op_iff.mpr fun n => by
    change (X.opEv a n (opMk (fun m => ρ m r) (fun _ _ hmn => h hmn r))).Degree 0
    rw [opEv_opMk]
    exact hd n r

@[simp] theorem of_atN (n) : (of ρ hd h).atN n = ρ n :=
  RingHom.ext fun r => opEv_opMk (fun m => ρ m r) (fun _ _ hmn => h hmn r) n

end Of

/-- Compatibility of a map with window actions. -/
def Respects (v : WAct Y a R) (f : Map X Y) : Prop :=
  ∀ r x, f.compAt a (w.act r x) = v.act r (f.compAt a x)

theorem respects_iff (v : WAct Y a R) (f : Map X Y) :
    w.Respects v f ↔ ∀ n r x,
      f.slot [n • a] (w.atN n r x) = v.atN n r (f.slot [n • a] x) := by
  constructor
  · intro he n r x
    obtain ⟨x, rfl⟩ := X.surjective_ev a n x
    rw [← ev_act, ← Map.ev_compAt, he, ev_act, Map.ev_compAt]
  · intro he r x
    exact comp_ext fun n => by rw [Map.ev_compAt, ev_act, he, ev_act, Map.ev_compAt]

theorem respects_id : w.Respects w (Map.id X) := by simp [Respects]

theorem respects_shift (b) : w.Respects w (X.shift b) := by
  intro r x
  rw [Map.compAt_shift, Map.map_shift]

theorem Respects.comp {w : WAct X a R} {v : WAct Y a R} {u : WAct Z a R}
    {g : Map Y Z} {f : Map X Y} (hg : v.Respects u g) (hf : w.Respects v f) :
    w.Respects u (g.comp f) := by
  intro r x
  simp only [Map.compAt_comp, Map.comp_apply, hf r, hg r]

variable {f : Map X Y}

/-- Action on a complete slot. -/
def atSlot (h : IsSlot ps f) (hc : Y.Complete a) : R →+* Map Y Y :=
  (h.eval hc).comp w.act

theorem degree_atSlot (h : IsSlot ps f) (hc : Y.Complete a) (r) :
    (w.atSlot h hc r).Degree 0 := h.degree_eval hc (w.degree r)

theorem atSlot_apply (h : IsSlot ps f) (hc : Y.Complete a) (r) (x : X) :
    w.atSlot h hc r (f x) = hc.desc f (w.act r (X.toComp a x)) :=
  h.eval_apply hc _ _

theorem atSlot_π (n : ℕ) :
    w.atSlot (X.isSlot_π _) (X.complete_slot a n) = w.atN n :=
  RingHom.ext fun r => IsSlot.eval_π (w.act r) n

/-- Induced window action on arbitrary slot. -/
def restrict (h : IsSlot ps f) : WAct Y a R :=
  ⟨(h.restrict a).comp w.act, fun r => h.degree_restrict (w.degree r)⟩

theorem respects_restrict (h : IsSlot ps f) : w.Respects (w.restrict h) f :=
  fun r x => (h.restrict_compAt (w.act r) x).symm

theorem restrict_eq (h : IsSlot ps f) (v : WAct Y a R) (hf : w.Respects v f) :
    w.restrict h = v := by
  apply ext
  intro r
  ext y
  obtain ⟨x, rfl⟩ := (h.stable_compAt a).surjective y
  rw [← w.respects_restrict h r, hf]

theorem atSlot_restrict {f' : Map Y Z} (h : IsSlot ps f) (h' : IsSlot qs f')
    (hc : Z.Complete a) :
    (w.restrict h).atSlot h' hc = w.atSlot (h'.comp h) hc :=
  RingHom.ext fun r => h.eval_restrict h' hc (w.act r)

end WAct

theorem IsSlot.complete_mem {f : Map X Y} (h : IsSlot ps f) (n : ℕ) (ha : n • a ∈ ps) :
    Y.Complete a :=
  h.complete ha le_rfl

/-- Window operators commute at every finite joint level. -/
def WComm (g : X.WOp a) (k : X.WOp b) : Prop :=
  ∀ n m : ℕ,
    let h := X.isSlot_π [n • a, m • b]
    Commute (h.eval (h.complete_mem n (by simp)) g) (h.eval (h.complete_mem m (by simp)) k)

/-- Window actions commute at every finite joint level. -/
def WAct.Joint (w : WAct X a R) (v : WAct X b S) : Prop :=
  ∀ r s, WComm (w.act r) (v.act s)

theorem joint_iff (w : WAct X a R) (v : WAct X b S) :
    w.Joint v ↔
    ∀ r s (n m : ℕ),
      let h := X.isSlot_π [n • a, m • b]
      Commute (w.atSlot h (h.complete_mem n (by simp)) r)
        (v.atSlot h (h.complete_mem m (by simp)) s) := .rfl

namespace WComm

variable {g : X.WOp a} {k : X.WOp b} {f : Map X Y}

theorem eval (he : WComm g k) (h : IsSlot ps f) (ha : Y.shift (n • a) = 0)
    (hb : Y.shift (m • b) = 0) :
    Commute (h.eval (complete_of_killed ha) g) (h.eval (complete_of_killed hb) k) := by
  let h' := X.isSlot_π [n • a, m • b]
  have hk : ∀ c ∈ [n • a, m • b], ∀ x, f (X.shift c x) = 0 := by
    intro c hc x
    rw [Map.map_shift]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [ha]; rfl
    · rw [hb]; rfl
  let v := h'.desc f hk
  have hga := h'.eval_factor h (h'.complete_mem n (by simp)) (complete_of_killed ha)
    v (h'.desc_apply f hk) g
  have hkb := h'.eval_factor h (h'.complete_mem m (by simp)) (complete_of_killed hb)
    v (h'.desc_apply f hk) k
  apply Map.ext
  intro y
  obtain ⟨x, rfl⟩ := h.surjective y
  rw [← h'.desc_apply f hk, Map.mul_apply, Map.mul_apply, ← hkb, ← hga, ← hga, ← hkb]
  exact congrArg v (Map.congr_fun (he n m).eq _)

theorem symm (he : WComm g k) : WComm k g :=
  fun m n => (he.eval _ (slot_shift_zero X (a := n • a) (by simp))
    (slot_shift_zero X (a := m • b) (by simp))).symm

theorem restrict (he : WComm g k) (h : IsSlot ps f) :
    WComm (h.restrict a g) (h.restrict b k) := by
  intro n m
  dsimp only
  rw [IsSlot.eval_restrict, IsSlot.eval_restrict]
  exact he.eval _ (slot_shift_zero Y (a := n • a) (by simp))
    (slot_shift_zero Y (a := m • b) (by simp))

end WComm

namespace WAct.Joint

variable {w : WAct X a R} {v : WAct X b S} {f : Map X Y}

theorem atSlot (he : w.Joint v) (h : IsSlot ps f) (ha : Y.shift (n • a) = 0)
    (hb : Y.shift (m • b) = 0) (r s) :
    Commute (w.atSlot h (complete_of_killed ha) r) (v.atSlot h (complete_of_killed hb) s) :=
  (he r s).eval h ha hb

theorem symm (he : w.Joint v) : v.Joint w :=
  fun s r => (he r s).symm

theorem restrict (he : w.Joint v) (h : IsSlot ps f) : (w.restrict h).Joint (v.restrict h) :=
  fun r s => (he r s).restrict h

end WAct.Joint

end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
