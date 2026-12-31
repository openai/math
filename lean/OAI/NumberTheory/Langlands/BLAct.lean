module

public import OAI.NumberTheory.Langlands.BL.Model
public import OAI.NumberTheory.Langlands.BF.BFBound
public import OAI.NumberTheory.Langlands.Length.BLLength

/-!
# Action on bounded lattices

Every bounded lattice can be presented as `BF.act e (base A)` for
a bounded isomorphism `e`. This gives the chart method for calculation:
e.g. reduce integrality between arbitrary lattices to base integrality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open BL

variable {C : Ac} [Abel C] [Tau C] {A B D : FB C}

namespace BF
variable {L L' : BL A} {M M' : BL B} {N : BL D}
variable {f g : Mor (bd C A) (bd C B)}

theorem Sends.mono (h : Sends f L M) (h₁ : L' ≤ L) (h₂ : M ≤ M') :
    Sends f L' M' :=
  fun x hx => h₂ (h x (h₁ hx))

@[simp] theorem sends_aid : Sends (aid _) L L' ↔ L ≤ L' := by
  simp only [Sends, run_aid]; exact ⟨fun h _ hx => h _ hx, fun h _ hx => h hx⟩

@[simp] theorem sends_zero (L : BL A) (M : BL B) : Sends 0 L M := by
  simp [Sends]

theorem sends_bd (u : Mor A B) :
    Sends ((bd C).map u) (base A) (base B) :=
  fun _ hx => map_base u hx

theorem sends_base_iff :
    Sends f (base A) (base B) ↔ ∃ u, (bd C).map u = f := by
  rw [← move_zero (base B), ← bound_iff]; simp [Bound]

theorem Sends.add (h : Sends f L M) (k : Sends g L M) :
    Sends (f+g) L M :=
  fun x hx => M.add_mem (h x hx) (k x hx)

theorem Sends.neg (h : Sends f L M) : Sends (-f) L M :=
  fun x hx => M.neg_mem (h x hx)

theorem Sends.sub (h : Sends f L M) (k : Sends g L M) :
    Sends (f-g) L M :=
  sub_eq_add_neg f g ▸ h.add k.neg

theorem Sends.seq {g : Mor (bd C B) (bd C D)}
    (h : Sends f L M) (k : Sends g M N) : Sends (f ≫ₐ g) L N :=
  fun x hx => k _ (h x hx)

theorem sends_inf : Sends f L (M ⊓ M') ↔ Sends f L M ∧ Sends f L M' := by
  simp [Sends, forall_and]

theorem sends_sup : Sends f (L ⊔ L') M ↔ Sends f L M ∧ Sends f L' M := by
  refine ⟨fun h => ⟨h.mono le_sup_left le_rfl, h.mono le_sup_right le_rfl⟩, ?_⟩
  rintro ⟨h,k⟩ _ ⟨x,hx,y,hy,rfl⟩
  rw [(bounded f).add_arg]
  exact M.add_mem (h x hx) (k y hy)

theorem Sends.inf (h : Sends f L M) (k : Sends f L' M') :
    Sends f (L ⊓ L') (M ⊓ M') :=
  sends_inf.mpr ⟨h.mono inf_le_left le_rfl, k.mono inf_le_right le_rfl⟩

theorem Sends.sup (h : Sends f L M) (k : Sends f L' M') :
    Sends f (L ⊔ L') (M ⊔ M') :=
  sends_sup.mpr ⟨h.mono le_rfl le_sup_left, k.mono le_rfl le_sup_right⟩

theorem Sends.move (h : Sends f L M) (t : ℝ) :
    Sends f (L.move t) (M.move t) :=
  (bounded _).sends_move h t

@[simp] theorem sends_move_move (t : ℝ) :
    Sends f (L.move t) (M.move t) ↔ Sends f L M :=
  ⟨fun h => by simpa using h.move (-t), fun h => h.move t⟩

theorem exists_sends_move (f : Mor (bd C A) (bd C B)) (L : BL A) (M : BL B) :
    ∃ t, Sends f L (M.move t) := by
  obtain ⟨s, h⟩ := exists_bound f
  rw [bound_iff] at h
  obtain ⟨t, ht⟩ := L.exists_upper
  obtain ⟨u, hu⟩ := ((base B).move s |>.move t).exists_le_move M
  exact ⟨u, (h.move t).mono ht hu⟩

variable (e : IsoA (bd C A) (bd C B))

@[simp] theorem run_inv_hom (x) : run e.hom (run e.inv x) = x := by
  rw [← run_seq, IsoA.inv_hom, run_aid]

@[simp] theorem run_hom_inv (x) : run e.inv (run e.hom x) = x :=
  run_inv_hom e.symm x

def tubeIso : Tube.Iso A B where
  toFun := run e.hom
  invFun := run e.inv
  left_inv := run_hom_inv e
  right_inv := run_inv_hom e
  bounded := bounded e.hom
  invBounded := bounded e.inv

set_option backward.isDefEq.respectTransparency.types false in
def ofTubeIso (e : Tube.Iso A B) : IsoA (bd C A) (bd C B) where
  hom := mkMor e e.bounded
  inv := mkMor e.symm e.invBounded
  hom_inv := BF.ext fun x => by simp
  inv_hom := BF.ext fun x => by simp

def act : BL A ≃o BL B :=
  (tubeIso e).lattice

theorem mem_act {x} : x ∈ act e L ↔ run e.inv x ∈ L := Iff.rfl

@[simp] theorem run_mem_act (x) :
    run e.hom x ∈ act e L ↔ x ∈ L := by
  rw [mem_act, run_hom_inv]

theorem act_le : act e L ≤ M ↔ Sends e.hom L M :=
  ⟨fun h x hx => h ((run_mem_act _ _).mpr hx),
   fun h x hx => by rw [← run_inv_hom e x]; exact h _ hx⟩

theorem le_act : M ≤ act e L ↔ Sends e.inv M L :=
  ⟨fun h _ hx => h hx, fun h _ hx => h _ hx⟩

theorem act_eq : act e L = M ↔ Sends e.hom L M ∧ Sends e.inv M L := by
  rw [le_antisymm_iff, act_le, le_act]

theorem sends_act (L : BL A) : Sends e.hom L (act e L) := (act_le e).mp le_rfl
theorem sends_act_inv (L : BL A) : Sends e.inv (act e L) L := (le_act e).mp le_rfl

theorem sends_act_dom {f : Mor (bd C B) (bd C D)} :
    Sends f (act e L) N ↔ Sends (e.hom ≫ₐ f) L N :=
  ⟨(sends_act e L).seq, fun h => by simpa using (sends_act_inv e L).seq h⟩

theorem sends_act_cod {f : Mor (bd C D) (bd C B)} :
    Sends f N (act e L) ↔ Sends (f ≫ₐ e.inv) N L := Iff.rfl

@[simp] theorem act_move (L : BL A) (t : ℝ) :
    act e (L.move t) = (act e L).move t :=
  (tubeIso e).lattice_move ..

@[simp] theorem act_refl (L : BL A) :
    act (IsoA.refl _) L = L := BL.ext fun _ => by simp [mem_act]

@[simp] theorem act_trans (e' : IsoA (bd C B) (bd C D)) (L : BL A) :
    act (e.trans e') L = act e' (act e L) := BL.ext fun _ => Iff.rfl

theorem act_symm : act e.symm = (act e).symm := rfl

@[simp] theorem act_symm_act (L : BL A) : act e.symm (act e L) = L :=
  (act e).symm_apply_apply _

@[simp] theorem act_act_symm (M : BL B) : act e (act e.symm M) = M :=
  (act e).apply_symm_apply _

@[simp] theorem act_bd_base (e : IsoA A B) :
    act ((bd C).iso e) (base A) = base B :=
  (act_eq _).mpr ⟨sends_bd e.hom, sends_bd e.inv⟩

@[simp] theorem act_tauIso (L : BL A) (t : ℝ) :
    act (tauIso t _) L = L.move (-t) :=
  BL.ext fun x => by simp [mem_act, mem_move]

theorem bGap_act {G : Type*} [AddCommMonoid G] [PartialOrder G] (ℓ : Length C G)
    (L L' : BL A) :
    ℓ.bGap (act e L) (act e L') = ℓ.bGap L L' :=
  ℓ.bGap_iso (tubeIso e) L L'

end BF

open BF
namespace BL

def chart (L : BL A) : IsoA (bd C L.model) (bd C A) :=
  ofTubeIso L.rebase.symm

@[simp] theorem chart_act (L : BL A) : act L.chart (base L.model) = L :=
  BL.ext fun x => L.rebase_mem_base x

theorem exists_chart (L : BL A) :
    ∃ (B : FB C) (e : IsoA (bd C B) (bd C A)), act e (base B) = L :=
  ⟨_, _, L.chart_act⟩

end BL
end OAI.NumberTheory.Langlands
