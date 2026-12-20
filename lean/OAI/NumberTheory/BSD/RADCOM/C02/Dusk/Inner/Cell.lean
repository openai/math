module

public import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Settle

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk.Inner

open Filter OAI.NumberTheory.RankCircuits Spectrum Momentum MeasureTheory
open scoped RealInnerProductSpace Pointwise

variable {S : Scene} {F : Frame S} {p : Nat.Primes}
variable {α : Type} [Finite α] [Nonempty α]


def view (F : Frame S) (x : F.M) : View F x (F.site x) := Classical.ofNonempty

lemma deep_posPart {A : Type*} [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A]
    {z : W p A} {a : ℝ} {k : ℕ} (h : W.Deep k a z) : W.Deep k a⁺ z :=
  (le_total a 0).elim (fun ha => W.deep_nonpos (max_le ha le_rfl)) fun ha =>
    h.mono (max_le le_rfl ha)

variable {U : Set F.M} (hU : Away U)
variable (x y : F.M) (f g : α → Ainf p) (k : ℕ) (a : ℝ)
include hU

lemma const (c : Ainf p) :
    cell F x (fun _ : α => c) k U a = 0 := by
  apply le_antisymm (Store.le_of_sat _) (token_nn _)
  intro u s _
  rw [(view F x).has_cell s hU]
  refine ⟨Store.held_const _, ?_⟩
  have e : (fun _ : α => c) = c • (1 : α → Ainf p) := by ext i; simp
  rw [e,map_smul,View.wproj_apply,map_one,Action.one_zero _ (view F x).base hU.cell hU.not_zero,
    smul_zero]
  exact W.deep_zero

lemma zero : cell F x f k U 0 = stamp S p (F.site x) f := by
  apply le_antisymm (Store.le_of_sat _) (stamp_le_cell hU)
  intro _ s h
  rw [(view F x).has_cell s hU]
  exact ⟨h,W.deep_nonpos le_rfl⟩

lemma nil : cell F x f 0 U a = stamp S p (F.site x) f := by
  apply le_antisymm (Store.le_of_sat _) (stamp_le_cell hU)
  intro _ s h
  rw [(view F x).has_cell s hU]
  exact ⟨h,W.deep_empty⟩

lemma empty (h : U = ∅) : cell F x f k U a = stamp S p (F.site x) f := by
  subst U
  apply le_antisymm (Store.le_of_sat _) (stamp_le_cell hU)
  intro _ s h
  rw [(view F x).has_cell s hU, View.wproj_apply, Action.empty]
  exact ⟨h,W.deep_zero⟩

lemma step {l} (h : k ≤ l) : cell F x f k U a ≤ cell F x f l U a := by
  refine Store.le_of_sat fun _ s => ?_
  rw [(view F x).has_cell s hU,(view F x).has_cell s hU]
  exact fun d => ⟨d.1,d.2.shorten h⟩

lemma mono {b} (h : a ≤ b⁺) : cell F x f k U a ≤ cell F x f k U b := by
  refine Store.le_of_sat fun _ s => ?_
  rw [(view F x).has_cell s hU,(view F x).has_cell s hU]
  exact fun d => ⟨d.1,(deep_posPart d.2).mono h⟩

lemma add : cell F x (f+g) k U a ≤ cell F x f k U a + cell F x g k U a := by
  refine Store.le_of_sat fun _ s => ?_
  simp only [Store.has_add,(view F x).has_cell s hU,map_add]
  rintro ⟨⟨hf,df⟩,⟨hg,dg⟩⟩
  exact ⟨hf.map₂ hg (· + ·),df.add dg⟩

lemma neg : cell F x (-f) k U a = cell F x f k U a := by
  have le (f : α → Ainf p) : cell F x (-f) k U a ≤ cell F x f k U a := by
    refine Store.le_of_sat fun _ s => ?_
    rw [(view F x).has_cell s hU,(view F x).has_cell s hU,map_neg]
    exact fun d => ⟨d.1.comp (-·),d.2.neg⟩
  exact le_antisymm (le f) (by simpa using le (-f))

lemma mod_p (he : ∀ i, (p.val : Ainf p) ^ k ∣ g i - f i) :
    cell F x g k U a ≤ cell F x f k U a + stamp S p (F.site x) g := by
  choose h hh using he
  refine Store.le_of_sat fun _ s => ?_
  rw [Store.has_add,(view F x).has_cell s hU,(view F x).has_cell s hU]
  rintro ⟨⟨-,df⟩,hg⟩
  refine ⟨hg,?_⟩
  have e : g = (p.val^k : Ainf p) • h + f := by
    rw [← sub_eq_iff_eq_add]; exact funext hh
  rw [e,map_add,map_smul,Algebra.smul_def,map_pow,map_natCast]
  exact (W.deep_of_p_pow_dvd (dvd_mul_right ..)).add df

lemma frob (j : ℤ) :
    cell F x (fun i => W.phi j (f i)) k (scale p j • U) (scale p j * a) = cell F x f k U a := by
  refine Store.eq_of_sat fun _ s => ?_
  rw [(view F x).has_cell s (hU.smul (scale_pos ..)),(view F x).has_cell s hU,
    View.wproj_apply,View.wproj_apply,← Model.Symbol.phi_wval]
  unfold scale
  rw [← Model.phi_e _ (view F x).base hU.cell, W.deep_phi]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h => h.mono fun _ _ h => (W.phi j).injective h,fun h => h.comp _⟩

omit hU [Finite α] [Nonempty α] in
-- Same as RankCircuits.W.Slope's Model.deep_e; avoid the import chain here.
private lemma deep_proj {M : Model S (Cp p)} {z : W p M.A} (hz : W.Deep k a z) :
    W.Deep k a (M.wact.e F U z) :=
  hz.apply (M.wact.e F U).toAddMonoidHom fun _ _ => by
    rw [← M.algebraMap_apply, ← Algebra.smul_def, ← Algebra.smul_def]
    exact (M.wact.e F U).map_smul _ _

lemma subset {V} (hV : Away V) (h : U ⊆ V) :
    cell F x f k U a ≤ cell F x f k V a := by
  refine Store.le_of_sat fun _ s => ?_
  rw [(view F x).has_cell s hV,(view F x).has_cell s hU,View.wproj_apply,View.wproj_apply]
  intro hv
  refine ⟨hv.1, ?_⟩
  simpa only [Action.inter _ (view F x).base hU.cell hV.cell, Set.inter_eq_left.mpr h] using
    deep_proj (F := (view F x).base) (U := U) k a hv.2

lemma cut {v : F.M} (hv : v ≠ 0) (b : ℝ) :
    cell F x f k U a =
      cell F x f k (U ∩ half v b) a + cell F x f k (U ∩ half (-v) (-b)) a := by
  have hc : IsCut U v b := ⟨hU.cell,hv, by simp [hU.not_zero]⟩
  have hl := hU.half v b
  have hr := hU.half (-v) (-b)
  apply le_antisymm
  · refine Store.le_of_sat fun _ s => ?_
    rw [Store.has_add,(view F x).has_cell s hU,(view F x).has_cell s hl,
      (view F x).has_cell s hr]
    rintro ⟨hl,hr⟩
    refine ⟨hl.1, ?_⟩
    rw [View.wproj_apply,← Action.cut _ (view F x).base hc]
    exact hl.2.add hr.2
  · exact add_le_token (subset hl _ _ _ _ hU Set.inter_subset_left)
      (subset hr _ _ _ _ hU Set.inter_subset_left)

lemma move {b} (h : ∀ q ∈ U, b ≤ (a⁺ - ⟪y-x,q⟫)⁺) :
    cell F y f k U b ≤ cell F x f k U a + stamp S p (F.site y) f := by
  refine Store.le_of_sat fun _ s => ?_
  rw [Store.has_add,(view F x).has_cell s hU,(view F y).has_cell s hU]
  rintro ⟨⟨hx,dx⟩,hy⟩
  refine ⟨hy, ?_⟩
  by_cases hb : b ≤ 0
  · exact W.deep_nonpos hb
  refine (view F x).move (view F y) hU.cell hx hy (deep_posPart dx) fun q hq => ?_
  exact le_sub_iff_add_le.mp ((le_max_iff.mp (h q hq)).resolve_right hb)

lemma pay (b : ℝ) :
    cell F x f k U a + cell F x f k U b ≤ cell F x f k U a +
      cash (k * (b⁺ - a⁺)⁺ * (Λ _).real U) := by
  let u := Store.root (cell F x f k U a)
  let s : Sat u := Classical.ofNonempty
  obtain ⟨hf,df⟩ := ((view F x).has_cell s hU).mp
    (show u.Has (cell F x f k U a) from Store.root_has.mpr le_rfl)
  have le : b - (b⁺ - a⁺)⁺ ≤ a⁺ :=
    sub_le_comm.mp ((sub_le_sub_right (le_max_left b 0) _).trans (le_max_left _ _))
  simpa [u] using (view F x).pay_cell_uniform s hU hf (posPart_nonneg _)
    ((deep_posPart df).mono le)

end OAI.NumberTheory.BSD.RADCOM.Dusk.Inner
