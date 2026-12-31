module

public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.AG.LinePic
public import OAI.NumberTheory.Langlands.BlochKato.Sight.Needle
public import OAI.NumberTheory.Langlands.AG.DimensionBasic
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus
import OAI.NumberTheory.Langlands.AG.Small
import OAI.NumberTheory.Langlands.AG.T0
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.Ample
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.QC.Sec.FunctionLocus

/-!
# Projecting with a typical linear subsystem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sight

open _root_.CategoryTheory AG Space QC AlgebraicGeometry.Langlands.EtaleTheory Filter

set_option autoImplicit false

open TopologicalSpace

variable {K : Type} [Field K] {X Y : Space ℤ}

lemma finite_of_ample [AmpleAPI] {f : X ⟶ Y} (hf : Proper f)
    (L : Line Y) (h : RelAmple f (L.pull f)) : FiniteMap f := by
  have one : RelAmple f (.one X) :=
    (h.mul_pull L.dual).of_iso ((Line.cls_eq_iff ..).mp
      (show Pic.pull f L.cls + Pic.pull f (-L.cls) = 0 by rw [map_neg,add_neg_cancel])).some
  let s : (unit X).Sec := 1
  have : IsIso s.away.ι := (Space.isIso_iff_bijective _).mpr fun _ =>
    ⟨fun _ _ => Subtype.ext,fun x => ⟨⟨x,(s.away_mem_function x).mpr isUnit_one⟩,rfl⟩⟩
  apply hf.finiteMap
  simpa using (Affine.of_isIso (inv s.away.ι)).comp (one.affine_away hf.universallyClosed s)


variable [T0Space X.Pt] [QuasiSober X.Pt] [NoetherianSpace X.Pt]

lemma top_finite {Z : Set X.Pt} (hc : IsClosed Z) {d : ℕ}
    (hd : ∀ x ∈ Z, dimCl x < (d : ℕ∞) + 1) :
    {x | x ∈ Z ∧ d ≤ dimCl x}.Finite := by
  obtain ⟨T,fin,c,h,rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  let g (i : T) := (h _ i.property).genericPoint
  have := fin.to_subtype
  apply (Set.finite_range g).subset
  rintro x ⟨⟨s,hs,hx⟩,q⟩
  let i : T := ⟨s,hs⟩
  have u : IsGenericPoint (g i) s := (h _ hs).isGenericPoint_genericPoint (c _ hs)
  have k : g i ≤ x := u.specializes hx
  refine ⟨i,k.eq_of_not_lt fun lt => (hd _ ⟨s,hs,u.mem⟩).not_ge ?_⟩
  exact (add_le_add_left q _).trans (dimCl_add_one_le lt)

variable {f : X ⟶ spec K} {L : Line X} (S : SecModel f L.sheaf) (h : VeryAmple f L)
include h

lemma sweep {n : ℕ} {Z : Set X.Pt} (hc : IsClosed Z) (hd : ∀ x ∈ Z, dimCl x < n) :
    ∀ᶠ t in run (aff K) S.P n, ∀ x ∈ Z, ∃ i, x ∈ (S.sec (t i)).nonvanishing := by
  induction n generalizing Z with
  | zero => exact Eventually.of_forall fun _ x hx => False.elim (by simpa using hd x hx)
  | succ n ih =>
    rw [run_succ]
    rw [Nat.cast_succ] at hd
    refine ((eventually_all_finite (top_finite hc hd)).mpr (fun x _ => avoid S h x)).mono ?_
    intro v hv
    have hc' := hc.sdiff ((S.sec v).isOpen_nonvanishing L.isLine.isBundle)
    refine (ih hc' (fun x hx =>
      lt_of_not_ge fun he => hx.2 (hv _ ⟨hx.1,he⟩))).mono ?_
    intro t ht x hx
    by_cases e : x ∈ (S.sec v).nonvanishing
    · exact ⟨0,e⟩
    · obtain ⟨i,g⟩ := ht x ⟨hx,e⟩
      exact ⟨i.succ,by simpa using g⟩

omit [T0Space X.Pt] [QuasiSober X.Pt] [NoetherianSpace X.Pt] in
lemma projection [Infinite K] [AmpleAPI] [EmbeddingAPI] [Grass.API]
    (hp : Proper f) (hs : Smooth f) {d : ℕ} (hd : FibersPureDim f d) :
    ∃ a : X ⟶ ProjSpace (spec K) (Fin (d+1)), a ≫ ProjSpace.π _ _ = f ∧
      FiniteMap a ∧ Pic.pull a (ProjSpace.O1 _ _).cls = L.cls ∧
      ∀ x, d ≤ dimCl x → x ∈ Sharp a := by
  have := hp.finiteType.noetherian
  have := pt_quasiSober X
  obtain ⟨S⟩ := SecModel.nonempty f L.sheaf
  have hz : PureDim X d := hd (Field.toIsField (aff K))
    (IsPullback.of_horiz_isIso (fst := 𝟙 _) (snd := f) (f := f) (g := 𝟙 _) ⟨rfl⟩)
  have k : ∀ x ∈ Set.univ, dimCl x < (d : ℕ∞) + 1 :=
    fun x _ => (ENat.lt_add_one_iff (by simp)).mpr (hz.dimCl_le x)
  obtain ⟨t,m,r⟩ := (((eventually_all_finite (top_finite isClosed_univ k)).mpr
    (fun x _ => sharp_run S h hs hd x)).and (sweep S h isClosed_univ
      (n := d+1) (by simpa using k))).exists
  have g : Generates (fun i => S.sec (t i)) :=
    (Line.generates_iff (L := L) _).mpr fun x => r x trivial
  let e := ProjSpace.liftIso f L _ g
  refine ⟨pencil S t g,rfl,?_,Line.cls_eq e,fun x hx => m x ⟨trivial,hx⟩ _⟩
  have b := (proper_projSpace (spec K) (Fin (d+1))).separated
  exact finite_of_ample (Proper.of_comp hp b) _ ((RelAmple.of_comp h.relAmple b).of_iso e.symm)

end OAI.NumberTheory.Langlands.BlochKato.Sight
