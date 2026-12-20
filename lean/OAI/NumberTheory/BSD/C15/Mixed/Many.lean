module

public import OAI.NumberTheory.BSD.C15.Mixed.Packet
public import OAI.NumberTheory.BSD.C14.Dual.NCylinderDefs
import OAI.NumberTheory.BSD.C14.Dual.NCylinder

/-!
# Finite mixed Künneth

Many-factor splitting exists with the multiplier law on product sections.
Construct by iterating binary splittings, choosing one head (uniformly
across shapes) at a time. No coherence with binary splitting is claimed
for the chosen existential witness `splitMany`.

Mixed packets are cylinders given a row supported on one component.
For binary splitting see `ManyPacket.lean`.
-/

namespace OAI.NumberTheory.BSD.Mixed

set_option autoImplicit false
noncomputable section

namespace Bank

open ShaFiniteness Stage Obj Function AC

variable {X : Case} {S : ArithSys} (F : Bank X S)
variable {ι : Type} [Fintype ι]

private theorem oneManyLaw [Unique ι] : ∃ p, F.ManyLaw (ι := ι) p := by
  classical
  let e (s : ι → Shape) := Bundle.tensorOne (fun i => F.obj (s i))
  let p (s : ι → Shape) (r : Shape) :
      F.obj r ⟶ᵦ Bundle.tensor (fun i => F.obj (s i)) :=
    if h : r = s default then h.symm ▸ (e s).symm.hom else 0
  have hp (s) : p s (s default) = (e s).symm.hom := dite_eq_left rfl
  refine ⟨p, ?_, ?_⟩
  · intro s r h
    rw [h.unary default, hp]
    exact (e s).symm.obj.bijective
  · intro s t r r' d f b h h' _ _
    rw [h.unary default, h'.unary default, hp, hp, Fintype.prod_unique]
    exact (tensorOne_sq (fun i => F.mul (s i) (t i) (f i))).vinv.w

variable [SplitAPI] [Horiz.OKAPI]

private theorem stepManyLaw [DecidableEq ι]
    (i : ι)
    (ih : ∃ p, F.ManyLaw (ι := {j // j ≠ i}) p) :
    ∃ p, F.ManyLaw (ι := ι) p := by
  obtain ⟨p, hp⟩ := ih
  let rest (s : ι → Shape) (j : {j // j ≠ i}) := s j
  let tail (s) := ∑ j, rest s j
  let split (s : ι → Shape) := Bundle.tensorSplit i (fun j => F.obj (s j))
  refine ⟨fun s r => (split s).symm.hom ∘ᵦ
    (F.obj (s i)).id ⊗ₕᵦ p (rest s) (tail s) ∘ᵦ F.split (s i) (tail s) r, ?_, ?_⟩
  · intro s r h
    let e := F.splitIso (h.split i)
    let e' := (Bundle.Iso.refl (F.obj (s i))).tens
      ((p (rest s) (tail s)).toIso (hp.bij (h.subtype _)))
    exact (e.trans (e'.trans (split s).symm)).obj.bijective
  · intro s t r r' d f b h h' hs hf
    have hr : Shape.Union (rest s) (tail s) := h.subtype _
    have hr' : Shape.Union (rest t) (tail t) := h'.subtype _
    let D := ∑ j : {j // j ≠ i}, d j
    let G := ∏ j : {j // j ≠ i}, f j
    let z := ∑ j : {j // j ≠ i}, b j
    have ht : (tail s).Step (tail t) D :=
      hr.step hr' fun j => hs j
    have hg : Horiz.OK X.E D G z :=
      Horiz.OK.prod fun j _ => hf j
    let α j := F.mul (s j) (t j) (f j)
    let β := F.mul (tail s) (tail t) G
    -- Pasting three squares: binary, IH, tensor coherence.
    have h₁ : Sq (F.split (s i) (tail s) r).fiber (F.split (t i) (tail t) r').fiber
        (F.mul r r' (∏ j, f j)) (α i ⊗ₕ β) := by
      rw [Fintype.prod_eq_mul_prod_subtype_ne f i]
      exact ⟨F.splitLaw.mul (h.split i) (h'.split i) (hs i) ht (hf i) hg⟩
    have h₂ : Sq (p (rest s) (tail s)).fiber (p (rest t) (tail t)).fiber β
        (Hom.tensor fun j : {j // j ≠ i} => α j) :=
      ⟨hp.mul hr hr' (fun j => hs j) (fun j => hf j)⟩
    exact ((h₁.vert ((Sq.vid _).tens h₂)).vert (tensorSplit_sq i α).vinv).w

private theorem exists_manyLaw [Nonempty ι] :
    ∃ p, F.ManyLaw (ι := ι) p := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
    let i : ι := Classical.ofNonempty
    rcases subsingleton_or_nontrivial ι with _ | _
    · let : Unique ι := ⟨⟨i⟩, fun _ => Subsingleton.elim ..⟩
      exact F.oneManyLaw
    · obtain ⟨j, hj⟩ := exists_ne i
      have : Nonempty {j // j ≠ i} := ⟨⟨j, hj⟩⟩
      have hcard : Fintype.card {j // j ≠ i} < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
      exact F.stepManyLaw i (ih _ hcard rfl)

end Bank

public theorem fillManyAPI [SplitAPI] [Horiz.OKAPI] : ManyAPI where
  manyLaw F := F.splitMany_spec F.exists_manyLaw

namespace Bank

open ShaFiniteness Stage Obj Function AC

variable {X : Case} {S : ArithSys} (F : Bank X S)
variable {d : Width} {f : ℕ+ → MarkVal} {b : Lit.Budget ⊤} {v : MarkRow}

private lemma dmap_dker {C : Stage} {A B D E : C.Obj}
    (l : A ≅ₒ B) (r : D ≅ₒ E) {g : A ⟶ₒ D} {j : B ⟶ₒ E}
    (sq : r.hom ∘ₒ g = j ∘ₒ l.hom) :
    r.hom.dmap j.dker = g.dker := by
  have h : l.hom.dcomap ⊥ = ⊥ := by rw [Iso.dcomap_eq, Hom.dmap_bot]
  unfold Hom.dker
  rw [← h, ← Hom.comp_dcomap, ← sq, Hom.comp_dcomap, Iso.dmap_dcomap]

variable {ι : Type} [Fintype ι] [Nonempty ι]
  {s : ι → Shape} {r : Shape}

variable [ManyAPI] [MulAPI] [Horiz.OKAPI]

public lemma splitMany_dker_mul (h : Shape.Union s r) (i : ι)
    (hd : GoodWidthIn (s i).z d) (hf : Horiz.OK X.E d f b) :
    (F.splitMany s r).fiber.dmap
      (dcyl (fun j => (F.obj (s j)).fiber) i (F.mul ((s i).dec d) (s i) f).dker)
      = (F.mul (r.dec d) r f).dker := by
  classical
  let w j := if j = i then d else 0
  let g j := if j = i then f else 1
  let t j := (s j).dec (w j)
  have h' : Shape.Union t (r.dec d) := h.dec_one i (hd.mono (s i).sub_z)
  have hw j : GoodWidthIn (s j).z (w j) := by
    unfold w
    split
    · subst j; exact hd
    · exact .zero
  have hg j : Horiz.OK X.E (w j) (g j) (if j = i then b else 0) := by
    unfold w g
    split
    · exact hf
    · exact Horiz.ok_one _
  have sq := F.manyLaw.mul h' h (fun j => .dec (h.left j) (hw j)) hg
  rw [show (∏ j, g j) = f by simp [g]] at sq
  have eq : (F.splitMany s r).fiber.dmap
      (Hom.tensor fun j => F.mul (t j) (s j) (g j)).dker =
      (F.mul (r.dec d) r f).dker :=
    dmap_dker (F.splitManyIso h').fiber (F.splitManyIso h).fiber sq
  rw [← eq, Hom.dker_tensor, dcyl_crossMany]
  congr 2
  funext j
  unfold t w g
  rcases eq_or_ne j i with rfl | hj
  · rw [update_self, ite_eq_left rfl, ite_eq_left rfl]
  · rw [update_of_ne hj, ite_eq_right hj, ite_eq_right hj, Shape.dec_zero, F.mulLaw.one (h.left j)]
    exact (Hom.id_dcomap _).symm

variable [Horiz.TorsAPI]

public lemma splitMany_j (h : Shape.Union s r) (i : ι) (hv : Horiz.WallRow (s i).z .E v)
    (P) (k) :
    (F.splitMany s r).fiber.dmap
      (dcyl (fun j => (F.obj (s j)).fiber) i (F.j (s i) v P k)) = F.j r v P k := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [F.j_neg hk, F.j_neg hk, dcyl_bot, Hom.dmap_bot]
  · rw [F.j_eq hk, F.j_eq hk]
    exact F.splitMany_dker_mul h i (hv.smul (h.left i).unif_z.2 k)
      (Horiz.ok_tors X.E hv.row P.isOfFinAddOrder hk)

public lemma splitMany_J (h : Shape.Union s r) (i : ι) (hv : Horiz.WallRow (s i).z .E v)
    (P) (k) :
    (F.splitMany s r).fiber.dmap
      (dcyl (fun j => (F.obj (s j)).fiber) i (F.J (s i) v P k)) = F.J r v P k := by
  let T := dcylCL (fun j => (F.obj (s j)).fiber) i
  change (F.splitMany s r).fiber.dmap (T (F.J _ v P k)) = _
  simp only [J_def, map_iSup, (F.splitMany s r).fiber.dgc.l_iSup]
  simp only [T, coe_dcylCL, F.splitMany_j h i hv]

end Bank
end
end OAI.NumberTheory.BSD.Mixed
