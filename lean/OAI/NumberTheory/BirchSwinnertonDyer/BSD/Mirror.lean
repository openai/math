module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Eta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPVector

/-!
# Étale readings of points

A mirror equation expresses coherence up to a reordering of word
coordinates. E.g., instead of writing associativity on points using a
specified associator on words, a mirror equation says the two resulting
points are indistinguishable in étale coordinates (after permuting
by product associativity).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD

open P2 SharedCat
open scoped SharedCat.Cut

namespace P3.Patch

variable {P : Type*} [Category* P] [Preadditive P]
variable {I J : Type} [Finite I]
  {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
  {F G : Sh J T (Obj P)}
variable {N : Net I T} {u : Skylight N F} {v : Skylight N G}
variable {s : Type} [Fintype s] [DecidableEq s] {B : Grid I N.P s}
variable (η : Splice u v B)

theorem Skylight.reg_cost (u : Skylight N F) (k) : QSlot.Reg F (N.cost k) :=
  (reg_iff_test ..).mpr fun r => (u.eval r).box.cost k

theorem Skylight.mono_Γ (u : Skylight N F) {x y : T} (p : x ≤ y) (k)
    (h : y ≤ x + N.cost k) : Mono ((Γ F).map (homOfLE p)) := by
  have := (u.reg_cost k).mono_map (homOfLE p) h
  exact inferInstanceAs (Mono (Limits.lim.map (F.map (homOfLE p))))


variable [Finite J]

theorem Splice.out_Γ_cancel (k hk) {d} {Z : Obj P} {f g : Z ⟶ (Γ G).obj d}
    (h : ∀ a, f ≫ (η.out k hk a).Γ.app d _ le_rfl =
      g ≫ (η.out k hk a).Γ.app d _ le_rfl) : f = g := by
  obtain ⟨l, hl⟩ := B⁻¹.clear
  have hle : 0 ≤ (N.cost k).val + (N.cost l).val :=
    add_nonneg (N.cost k).2 (N.cost l).2
  have := v.mono_Γ (x := d) (le_add_of_nonneg_right hle) (k+l) (by rw [N.cost_add]; exact le_rfl)
  apply (cancel_mono ((Γ G).map (homOfLE (le_add_of_nonneg_right hle)))).mp
  change f ≫ ((Sat.id G).relax hle).Γ.app d _ le_rfl = g ≫ ((Sat.id G).relax hle).Γ.app d _ le_rfl
  rw [← η.out_back k hk l hl, Sat.Γ_sum, Sat.sum_app, Preadditive.comp_sum,
    Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Sat.Γ_comp, Sat.comp_app', ← Category.assoc, h, Category.assoc]

variable [HasVectors (Obj P)]

theorem Splice.out_pt_cancel (k hk) {x y : Pt G} (h : x.deg = y.deg)
    (he : ∀ a, (η.out k hk a).pt x = (η.out k hk a).pt y) : x = y := by
  rcases x with ⟨d,v⟩; rcases y with ⟨d',w⟩; cases h
  apply Pt.mk_eq_mk.mpr
  apply Vec.ext
  apply η.out_Γ_cancel k hk
  intro a
  exact congrArg Vec.hom (Pt.mk_eq_mk.mp (he a))

theorem Skylight.cancel_pts (u : Skylight N F) {x y z : Pt F}
    (h : x ≤ z) (k : y ≤ z) (eq : x.deg = y.deg)
    (l) (hle : z.deg ≤ x.deg + N.cost l) : x = y := by
  rcases x with ⟨d,v⟩; rcases y with ⟨d',w⟩; cases eq
  obtain ⟨h,he⟩ := h
  obtain ⟨k,ke⟩ := k
  have := u.mono_Γ h l hle
  apply Pt.mk_eq_mk.mpr
  apply Vec.ext
  rw [← cancel_mono ((Γ F).map (homOfLE h))]
  exact congrArg Vec.hom (he.trans ke.symm)

theorem Splice.out_pt_le (x : Pt G) {k l} (h : k ≤ l) (hk : B.Clears k) (a) :
    (η.out k hk a).pt x ≤ (η.out l (hk.mono h) a).pt x := by
  rw [← η.relax_out h hk]
  exact Sat.pt_relax ..

end P3.Patch

namespace P4.Sense
open P3 Patch

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I) {x y z : Wrd I}

/-- The two points have equal degree and étale coordinates. -/
structure Mirror (v : Pt (S.X x)) (w : Pt (S.X y)) (e : x.ι ≃ y.ι) : Prop where
  deg : v.deg = w.deg
  out (k hx hy a) : ((S.eta x).out k hx a).pt v = ((S.eta y).out k hy (e a)).pt w

namespace Mirror
variable {S}
variable {u v : Pt (S.X x)} {w w' : Pt (S.X y)} {t : Pt (S.X z)}
variable {e : x.ι ≃ y.ι} {f : y.ι ≃ z.ι}

/-- A single common clearance suffices. -/
theorem of_out (h : v.deg = w.deg)
    (k) (hx : (S.basis x).Clears k) (hy : (S.basis y).Clears k)
    (he : ∀ a, ((S.eta x).out k hx a).pt v = ((S.eta y).out k hy (e a)).pt w) :
    S.Mirror v w e := by
  refine ⟨h, fun l lx ly a => ?_⟩
  have hk : k ≤ l+k := le_add_self
  have hl : l ≤ l+k := le_self_add
  have high := Pt.eq_of_common ((S.eta x).out_pt_le v hk hx a)
    ((he a) ▸ (S.eta y).out_pt_le w hk hy (e a))
    (by simp only [Sat.deg_pt,h])
  exact (S.sky 1).cancel_pts ((S.eta x).out_pt_le v hl lx a)
    (high ▸ (S.eta y).out_pt_le w hl ly (e a))
    (by simp only [Sat.deg_pt,h])
    k (by rw [Sat.deg_pt, Sat.deg_pt, Net.cost_add, add_assoc]; exact le_rfl)

theorem refl (v : Pt (S.X x)) : S.Mirror v v (.refl _) :=
  ⟨rfl, fun _ _ _ _ => rfl⟩

theorem eq (h : S.Mirror u v (.refl _)) : u = v :=
  let ⟨k,hk⟩ := (S.basis x).clear
  (S.eta x).out_pt_cancel k hk h.deg (h.out k hk hk)

@[simp] theorem mirror_refl : S.Mirror u v (.refl _) ↔ u = v :=
  ⟨eq, by rintro rfl; exact refl _⟩

theorem symm (h : S.Mirror v w e) : S.Mirror w v e.symm :=
  ⟨h.deg.symm, fun k hy hx b => by rw [h.out k hx hy, Equiv.apply_symm_apply]⟩

theorem trans (h : S.Mirror v w e) (h' : S.Mirror w t f) : S.Mirror v t (e.trans f) := by
  obtain ⟨i,hi⟩ := (S.basis x).clear
  obtain ⟨j,hj⟩ := (S.basis y).clear
  obtain ⟨k,hk⟩ := (S.basis z).clear
  refine of_out (h.deg.trans h'.deg) (i ⊔ j ⊔ k)
    (hi.mono (le_sup_left.trans le_sup_left)) (hk.mono le_sup_right) (fun a => ?_)
  rw [h.out _ _ (hj.mono (le_sup_right.trans le_sup_left)), h'.out _ _ (hk.mono le_sup_right)]
  rfl

theorem unique (h : S.Mirror v w e) (h' : S.Mirror v w' e) : w = w' := by
  have := h.symm.trans h'
  rwa [Equiv.symm_trans_self, mirror_refl] at this

end Mirror
end P4.Sense
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
