module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.LensAction

/-!
# The lens as a trial

Assuming neutral bounds, get a new trial. Structural symmetries
and movement estimates are compatible with the lens tilt because
it acts on another axis. The mixed strip excess rule passes
through the tilt by the intersection valuation rules.

Given a ballot, the same construction produces a ballot, with
dotted votes. Its references contain at least the dots of the
original references.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet.Lens

open OAI.NumberTheory.HeckeWeil.AR

variable {S : Studio} {P : Carpet S} {σ : Setup P} {T : Trial σ} {H : S.Obj}
variable (L : Lens T H) {A B C : S.Obj}

section Movement

/-- Raw movement differences unchanged. -/
lemma raw_diff {f : S.Hom A B} (hf : S.IsIso f) (x) :
    (L.raw B).deg (T.Q.map (S.whisker H f) x) - (L.raw A).deg x =
      T.Q.deg (T.Q.map (S.whisker H f) x) - T.Q.deg x := by
  rw [L.raw_deg, L.raw_deg, T.Q.row_whisker _ hf, T.Q.len_map_iso (hf.whisker H)]
  ring

lemma move {f : S.Hom A B} {k} (hf : S.IsIso f) (hm : T.Q.Move (S.whisker H f) k) :
    L.Q.Move f k where
  reg x := by rw [L.reg_iff, L.reg_iff, L.val_map_iso hf, hm.reg]
  lip {x y} hx hy := by
    simp only [L.deg_eq, ← sub_div]
    have h (a b c d e f : ℝ) :
        (a - e - (b - f)) - (c - e - (d - f)) = a - b - (c - d) := by ring
    rw [L.val_map_iso hf, L.val_map_iso hf, h, L.raw_diff hf, L.raw_diff hf, abs_div, abs_of_pos L.pos, Cut.distance,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hm.lip hx hy) L.pos.le

lemma glide {f : S.Hom A B} {k} (g : P.Glide f k) :
    L.Q.Glide f k where
  iso := g.iso
  nonneg := g.nonneg
  move_whisker C := L.move (g.iso.whisker C) (((T.glide g).whisker C).move_whisker H)

end Movement

section Block

variable {i : S.Hom A C} {j : S.Hom B C} {p q} (d : S.Double i j p q)
include d

lemma val_block (x y) :
    (L.Q.block i j x y).val = T.Q.block (S.whisker H i) (S.whisker H j) x.val y.val := by
  rw [block, Cut.val_sup, L.val_map, L.val_map, sup_sup_sup_comm, sup_idem]
  change _ ⊔ T.Q.block _ _ _ _ = _
  refine sup_of_le_right ?_
  rw [← T.Q.block_right d]
  exact T.Q.block_mono x.lower y.lower

lemma raw_block (hs : T.Q.Split (S.whisker H i) (S.whisker H j))
    {x y} (hx : T.Q.Reg x) (hy : T.Q.Reg y) :
    (L.raw C).deg (T.Q.block (S.whisker H i) (S.whisker H j) x y) =
      (L.raw A).deg x + (L.raw B).deg y := by
  rw [L.raw_deg, hs.deg hx hy, T.Q.len_block (d.whisker H), T.Q.row_block _ d,
    L.raw_deg, L.raw_deg]
  ring

lemma split (hs : T.Q.Split (S.whisker H i) (S.whisker H j)) : L.Q.Split i j where
  reg x y := by rw [L.reg_iff, L.reg_iff, L.reg_iff, L.val_block d, hs.reg]
  deg {x y} hx hy := by
    rw [L.deg_eq, L.deg_eq, L.deg_eq, L.val_block d, L.raw_block d hs hx hy,
      ← T.Q.block_right d L.a,
      L.raw_block d hs (T.reg_right L.sha.reg _) (T.reg_right L.sha.reg _),
      add_sub_add_comm, add_div]

end Block

lemma sym : L.Q.Sym where
  split_ctx C A B :=
    L.split ((S.double A B).whisker C) ((T.sym.split_ctx (H*C) A B).cong
      _ _ _ (S.whisker_assoc H C _) (S.whisker_assoc H C _))
  braid_ctx C A B :=
    (L.glide (σ.input.toSym.glide_braid A B)).move_whisker C

section Mixed

/-- Degree transformed on a mixed strip: the raw tilt adjustment
consists exactly of its values on the two cuts times the
corresponding widths. -/
lemma raw_strip {x x' : L.Q.Cut A} (h : x ≤ x') (y : P.Cut B) :
    (L.raw (A*B)).deg (L.Q.strip x x' (L.e.cut y)).val =
      T.Q.deg (T.Q.strip x.val x'.val (T.e.cut y)) +
      ((L.raw A).deg x.val - T.Q.deg x.val) * P.rk B +
      (((L.raw A).deg x'.val - T.Q.deg x'.val) -
        ((L.raw A).deg x.val - T.Q.deg x.val)) * len y := by
  have h' := Cut.val_le.mpr h
  rw [L.val_strip, L.raw_deg, T.Q.deg_map_transport, T.Q.len_map_transport,
    T.Q.len_strip h' (T.orth ..) (T.orth ..), T.Q.row_assoc,
    T.Q.row_strip _ h' (fun z => T.orth z y),
    T.e.len_cut, T.rk, L.raw_deg, L.raw_deg]
  ring

lemma raw_bottom (A B) :
    (L.raw (A*B)).deg (T.Q.right L.a (A*B)) =
      (L.raw A).deg (T.Q.right L.a A) * P.rk B + len (T.Q.right L.a A) * P.total B := by
  rw [L.raw_right L.sha, L.raw_right L.sha, T.Q.rk_mul, T.total_mul, T.Q.len_right,
    ← T.rk, ← T.total]
  ring

variable {x x' : L.Q.Cut A} {y : P.Cut B}
variable (hx : L.Q.Reg x) (hx' : L.Q.Reg x') (h : x ≤ x') (hy : P.Reg y)
include hx hx' h hy

lemma reg_strip : L.Q.Reg (L.Q.strip x x' (L.e.cut y)) := by
  rw [L.reg_iff, L.val_strip, T.Q.reg_map_transport]
  exact T.reg_strip hx hx' (Cut.val_le.mpr h) hy

lemma bound_strip :
    L.Q.deg x * P.rk B + len x * P.total B +
        (L.Q.deg x' - L.Q.deg x) * len y + (len x' - len x) * P.deg y ≤
      L.Q.deg (L.Q.strip x x' (L.e.cut y)) := by
  rw [L.deg_eq, L.deg_eq, L.deg_eq, L.raw_strip h, L.raw_bottom,
    Cut.length x, Cut.length x']
  simp only [← sub_div, div_mul_eq_mul_div, ← add_div]
  apply div_le_div_of_nonneg_right _ L.pos.le
  linarith only [T.bound_strip hx hx' (Cut.val_le.mpr h) hy]

lemma twist_strip {f : S.Hom B C} {k} (g : P.Glide f k) :
    L.Q.deg (L.Q.strip x x' (L.e.cut (P.map f y))) -
        L.Q.deg (L.Q.strip x x' (L.e.cut y)) =
      len x * (P.total C - P.total B) +
        (len x' - len x) * (P.deg (P.map f y) - P.deg y) := by
  rw [L.deg_eq, L.deg_eq, L.raw_strip h, L.raw_strip h, L.raw_bottom, L.raw_bottom,
    P.len_map_iso g.iso, P.rk_iso g.iso, Cut.length x, Cut.length x']
  simp only [← sub_div, div_mul_eq_mul_div, ← add_div]
  congr 1
  linarith only [T.twist_strip g hx hx' (Cut.val_le.mpr h) hy]

end Mixed

structure Allowed (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  le : δ ≤ 1
  band {A : S.Obj} : σ.N A → L.Q.Band A δ

@[instance_reducible] def trial {δ} (ok : L.Allowed δ) : Trial σ where
  Q := L.Q
  e := L.e
  tol := δ
  tol_nonneg := ok.nonneg
  tol_le := ok.le
  sym := L.sym
  total A := (L.total A).trans (T.total A)
  glide := L.glide
  band := ok.band
  orth := L.orth
  reg_strip := L.reg_strip
  bound_strip := L.bound_strip
  twist_strip g _ _ _ _ hx hx' h hy := L.twist_strip hx hx' h hy g

section Vote

variable {W : Ballot σ} (M : Lens W.toTrial H) {δ} (ok : M.Allowed δ)

@[instance_reducible] def ballot : Ballot σ where
  toTrial := M.trial ok
  vote r := M.dot (W.vote r)
  reg_vote r := M.reg_dot (W.reg_vote r)

lemma vote (r : Request P A) : (M.ballot ok).vote r = M.dot (W.vote r) := rfl

lemma read (u : Ref P A) : M.dot (W.read u) ≤ (M.ballot ok).read u := by
  cases u with
  | old x => exact (M.cut x).ge
  | gen => exact le_rfl
  | cyl r B => exact (M.dot_right (W.vote r) B).le
  | pre f r => exact M.dot_comap_le f _

lemma tint_le (r : Request P A) (x : M.Cut A) :
    ((W.tint r).map M.dot).val x ≤ ((M.ballot ok).tint r).val x :=
  mul_le_mul_of_nonneg_left
    (add_le_add
      (len_mono (inf_le_inf le_rfl (M.read ok r.refs.u)))
      (len_mono (inf_le_inf le_rfl (M.read ok r.refs.v))))
    r.refs.nonneg

end Vote

end OAI.NumberTheory.BSD.RADCOM.Carpet.Lens
