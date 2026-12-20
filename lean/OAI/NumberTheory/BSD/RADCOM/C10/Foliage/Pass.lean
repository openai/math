module
public import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Peel

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Coh.Integral
variable {W : Coh} {A B : W.C.Ob} {f : W.G.Arr} {U X : W.G.Cut}
variable {ι : Type*} [Fintype ι]

/-- Transport pressure on X along a map injective on a clear envelope of X. -/
lemma P_exit (h : W.Integral A B f) (nb : W.Neutral B) (u : W.Clear A U)
    (e : f.dropLen U = 0) (x : X ≤ U) (p : Pens ι W.G.Cut) (t : ℝ) :
    ((W.D B).restrict (· ≤ f.map X)).P p t =
      ((W.D A).restrict (· ≤ X)).P (p.map f.comap) t := by
  have l : U ≤ f.src.full := by rw [h.on.src]; exact u.le
  have eq y (r : W.Reg A y) (m : y ≤ U) :
      (W.D B).pObj p t (f.map y) = (W.D A).pObj (p.map f.comap) t y := by
    have d : W.deg B (f.map y) = W.deg A y := by
      refine le_antisymm ((u.neutral.le_deg_comap nb (h.reg_map r) h).trans ?_)
        (u.neutral.le_deg_map r h)
      simpa only [u.eq, zero_add, Arr.recover l e m] using
        u.neutral.le_deg_inf u.reg (h.reg_comap (h.reg_map r))
    simp only [Deg.pObj, D_deg, d, Arr.len_map_drop (m.trans l), Arr.dropLen_of_le e m,
      sub_zero, Pens.loss_eq, f.gap_map (m.trans l)]
    rfl
  rw [Deg.P_eq_sSup, Deg.P_eq_sSup]
  apply congrArg sSup
  ext
  simp only [Set.mem_image, Set.mem_ofPred_eq, Deg.reg_restrict, D_Reg, Deg.pObj_restrict]
  constructor
  · rintro ⟨y, ⟨r, m⟩, rfl⟩
    have k := u.reg.inf (h.reg_comap r)
    refine ⟨_, ⟨k, ?_⟩, ?_⟩
    · exact (inf_le_inf le_rfl (f.comap_mono m)).trans_eq (Arr.recover l e x)
    · rw [← eq _ k inf_le_left, Arr.map_inf_comap, inf_eq_right.mpr (m.trans (f.map_mono x))]
  · rintro ⟨y, ⟨r, m⟩, rfl⟩
    exact ⟨_, ⟨h.reg_map r, f.map_mono m⟩, eq _ r (m.trans x)⟩

end Coh.Integral

namespace Sheet.Arr
variable {C : Sheet} [C.Length] [C.Complete] {ι : Type*}

lemma len_meets_image {f : C.Arr} {U} (u : U ≤ f.src.full) (e : f.dropLen U = 0)
    (V : ι → C.Cut) :
    len (meets (f.map U) V) = len (meets U fun i => f.comap (V i)) := by
  let M := meets (f.map U) V
  have eq : U ⊓ f.comap M = meets U (fun i => f.comap (V i)) := by
    unfold M
    rw [comap_meets]
    apply le_antisymm (le_meets inf_le_left fun _ => inf_le_right.trans (meets_le ..))
    refine le_inf (meets_le_self ..) (le_meets ((meets_le_self ..).trans ?_) (fun _ => meets_le ..))
    rw [comap_map, inf_eq_left.mpr u]
    exact le_sup_right
  rw [← eq, ← sub_zero (len (U ⊓ _)), ← dropLen_of_le e (inf_le_left (b := f.comap M)),
    ← len_map_drop (inf_le_left.trans u), map_inf_comap, inf_eq_right.mpr (meets_le_self ..)]

variable [C.Tensor] [C.Rectangle] [C.PureRects]

omit [C.Length] [C.Complete] in
lemma swap_pull {f g q : C.Arr} {T X Z A B : C.Ob}
    (hf : f :ₒ T ⟶ X) (hg : g :ₒ A ⟶ B) (hq : q :ₒ X ⟶ Z) {V} (v : V ≤ B.full) :
    (X.swap B ⊚ f * g).comap ((B.id * q).comap (V * Z.full)) =
      T.cross A (q ⊚ f).ker (g.comap V) := by
  rw [← comap_comp, ← comp_assoc, ← Ob.swap_nat_on hq ⟨B.src_id, B.tgt_id⟩, comp_assoc,
    ← comp_mul_comp (hf.tgt.trans hq.src.symm) (hg.tgt.trans B.src_id.symm),
    id_comp hg.tgt, comap_comp, Ob.comap_swap_mul le_rfl v]
  · have c := comap_mul_cross (f := q ⊚ f) (g := g) bot_le
      (V := V) (by rwa [hg.tgt])
    simpa [Ob.cross, hf.src, hg.src, hq.tgt, hg.tgt] using c
  · simp [hq.tgt, hg.tgt]
  · simp [hq.src]

omit [C.Length] [C.Complete] [C.Rectangle] [C.PureRects] in
lemma swap_apart {X B : C.Ob} (h : X.Apart B) (Y : C.Ob) :
    B.id * X.swap Y = X.swap (B * Y) := by
  rw [Ob.swap_mul_right, h.swap, h.eq, ← Ob.id_mul, comp_id (by simp [mul_assoc])]

variable [C.ProductLength] [C.Biexact] [C.Ab]

/-- Exit center along f, others along g. Further exits q at center.
Arbitrary targets incorporating spectator Y. -/
lemma len_after {f g : C.Arr} {T X A B : C.Ob} {U}
    (hf : f :ₒ T ⟶ X) (hg : g :ₒ A ⟶ B)
    (u : U ≤ (T*A).full) (e : (f*g).dropLen U = 0) (a : X.Apart B)
    {Y : C.Ob} {Z : ι → C.Ob} {q : ι → C.Arr} (hq : ∀ i, q i :ₒ X ⟶ Z i)
    {V : ι → C.Cut} (v : ∀ i, V i ≤ (B*Y).full) :
    len (meets ((B.id * X.swap Y).map ((f*g).map U * Y.full)) fun i =>
      (B.id * Y.id * q i).comap (V i * (Z i).full)) =
    len (meets (U * Y.full) fun i =>
      T.cross (A * Y) (q i ⊚ f).ker ((g * Y.id).comap (V i))) := by
  have hu : U ≤ (f*g).src.full := by rwa [src_mul, hf.src, hg.src]
  have hu' : U * Y.full ≤ (f*g*Y.id).src.full := by
    rw [src_mul, Ob.src_id]
    exact Cut.mul_le_full hu le_rfl
  rw [swap_apart a, ← map_mul_id hu le_rfl, ← map_comp, len_meets_image]
  · simp only [mul_assoc f, ← Ob.id_mul, fun i => swap_pull hf (hg.mul ⟨Y.src_id, Y.tgt_id⟩) (hq i) (v i)]
  · exact hu'
  · rw [dropLen_comp hu' (by simp [hf.tgt, hg.tgt, mul_assoc]), dropLen_mul_id hu, e,
      (X.mono_swap _).dropLen, zero_mul, add_zero]

end Sheet.Arr
end OAI.NumberTheory.BSD.RADCOM
