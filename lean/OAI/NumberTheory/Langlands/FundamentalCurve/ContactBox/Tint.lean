module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Read
public import OAI.NumberTheory.Langlands.TensorPP.InsertPP
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.PP.TrackBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

/-!
# Reversed unit-rank cuts and their insertion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox


open scoped Ac

/-- Rank-normalized dual. -/
def Tint (A : Type) := Aᵒᵈ

section
variable {A B : Type}

def rev (x : A) : Tint A := OrderDual.toDual x

variable [Lattice A]

instance : Lattice (Tint A) := inferInstanceAs (Lattice Aᵒᵈ)

lemma rev_inf (x y : A) : rev (x ⊓ y) = rev x ⊔ rev y := rfl
lemma rev_sup (x y : A) : rev (x ⊔ y) = rev x ⊓ rev y := rfl
lemma rev_le {x y : A} : rev x ≤ rev y ↔ y ≤ x := Iff.rfl

variable [BoundedOrder A] [Lattice B] [BoundedOrder B]

instance : BoundedOrder (Tint A) := inferInstanceAs (BoundedOrder Aᵒᵈ)

lemma rev_top : rev (⊤ : A) = ⊥ := rfl
lemma rev_bot : rev (⊥ : A) = ⊤ := rfl
lemma rev_compl {x y : A} (h : IsCompl x y) : IsCompl (rev x) (rev y) :=
  ⟨h.codisjoint,h.disjoint⟩

def revMap (f : BoundedLatticeHom A B) : BoundedLatticeHom (Tint A) (Tint B) where
  toFun x := rev (f x)
  map_sup' x y := f.map_inf' x y
  map_inf' x y := f.map_sup' x y
  map_bot' := map_top f
  map_top' := map_bot f

variable [Ranked A]

def revRank (x : A) := (rk (⊤ : A) - rk x) / (rk (⊤ : A) - rk (⊥ : A))

instance : Ranked (Tint A) where
  rk := @revRank A _ _ _
  rk_strictMono := by
    intro (x : A) (y : A) h
    have lt := rk_strictMono (show y < x from h)
    exact div_lt_div_of_pos_right (sub_lt_sub_left lt _) (sub_pos.mpr
      (lt_of_le_of_lt (rk_mono bot_le) (lt_of_lt_of_le lt (rk_mono le_top))))
  rk_sup_add_rk_inf (x y : A) := by
    change revRank (x ⊓ y) + revRank (x ⊔ y) = revRank x + revRank y
    unfold revRank
    rw [← add_div,← add_div]
    congr 1
    linarith [rk_sup_add_rk_inf x y]

lemma gap_rev (x y : A) : gap (rev x) (rev y) = gap y x / gap (⊤ : A) ⊥ := by
  change revRank x - revRank (x ⊔ y) = _
  rw [gap_eq y x, gap, top_inf_eq, sup_comm y]
  unfold revRank
  rw [← sub_div]
  ring

lemma tint_zero : rk (⊥ : Tint A) = 0 := by
  change revRank (⊤ : A) = _
  simp [revRank]

end

variable {R : Ac.{0}} (P : RankPP R) {U V : R}

lemma rk_rev (x : P.pred U) :
    rk (rev x) = (rk (⊤ : P.pred U) - rk x) / rk (⊤ : P.pred U) := by
  change revRank x = _
  simp [revRank]

lemma tint_one (h : 0 < rk (⊤ : P.pred U)) : rk (⊤ : Tint (P.pred U)) = 1 := by
  change rk (rev (⊥ : P.pred U)) = _
  rw [rk_rev,P.rk_bot,sub_zero,div_self h.ne']

lemma rank_iso (i : IsoA U V) (x : P.pred U) : rk (P.map i.hom x) = rk x :=
  P.len.map_iso_hom i x

variable [Tensor R] {α : Type} (W : α → R) {X Y Z : Ctx α}

section
variable {P} (T : TensorPP P.toRawPP)

def put (e : X.Emb Y) :
    BoundedLatticeHom (P.pred (X.eval W)) (P.pred (Y.eval W)) where
  toFun := T.insert e W
  map_sup' := T.insert_sup e W
  map_inf' := T.insert_inf e W
  map_top' := T.insert_top e W
  map_bot' := T.insert_bot e W

lemma put_trans (e : X.Emb Y) (f : Y.Emb Z) (x) :
    put W T (e.trans f) x = put W T f (put W T e x) :=
  T.insert_trans e f W x

lemma put_left (X Y : Ctx α) (x) :
    put W T (.inl X Y) x = T.cyl (Y.eval W) x :=
  T.insert_inl X Y W x

lemma put_right (X Y : Ctx α) (x) :
    put W T (.inr X Y) x = T.lcyl (X.eval W) x :=
  T.insert_inr X Y W x

lemma put_iso (i : X.Iso Y) (x) :
    put W T i.emb x = P.map (i.coh W).hom x :=
  T.insert_iso i W x

lemma put_sub {e : X.Emb Z} {f : Y.Emb Z} (h : e.Sub f) (x) :
    put W T e x ∈ Set.range (put W T f) :=
  ⟨put W T (e.factor f h) x, by rw [← put_trans,Ctx.Emb.factor_trans]⟩

lemma tint_put (cyl : ∀ Y, ∃ c : ℝ, ∀ {U} (x : P.pred U), rk (T.cyl Y x) = rk x * c)
    (e : X.Emb Y) (h : 0 < rk (⊤ : P.pred (Y.eval W))) (x) :
    rk (rev (put W T e x)) = rk (rev x) := by
  obtain ⟨c,hc⟩ := cyl (e.split.rest.eval W)
  have eq y : rk (put W T e y) = rk y * c :=
    (rank_iso P (e.split.iso.coh W) _).trans (hc y)
  have m := eq ⊤
  rw [map_top] at m
  rw [m] at h
  rw [rk_rev,rk_rev,m,eq,← sub_mul]
  exact mul_div_mul_right _ _ (right_ne_zero_of_mul h.ne')

end

variable {S : WireSys R} {p : WinRead S} {d : ℝ}

lemma tint_wire (e : X.Emb Y) (h : 0 < S.mass (Y.eval W)) (x) :
    rk (rev (put W S.ten e x)) = rk (rev x) :=
  tint_put W S.ten (fun _ => ⟨_,S.rk_cyl _⟩) e h x

lemma sp_iso (g : p.Good d) (i : IsoA U V) (x : S.pred U) :
    p.sp (S.map i.hom x) = p.map i.hom (p.sp x) :=
  g.obs.sp_map_iso i x

lemma put_sp (g : p.Good d) (e : X.Emb Y) (x) :
    p.sp (put W S.ten e x) = put W p.ten e (p.sp x) :=
  (sp_iso g (e.split.iso.coh W) _).trans (congrArg _ (g.sp_cyl _ _))

lemma put_mark (g : p.Good d) (e : X.Emb Y) (t) :
    put W p.ten e (p.mark t _) = p.mark t _ :=
  Eq.trans (congrArg (p.map (e.split.iso.coh W).hom) (g.cyl_mark _ _ _))
    ((p.mark t).iso (e.split.iso.coh W))

section
variable (g : p.Good d) (hd : 0 < d)
include g hd

lemma tint_read_size : rk (⊤ : p.pred U) = d * S.mass U := by
  rw [g.rk_top,max_eq_left hd.le]

lemma tint_read (h : 0 < S.mass (Y.eval W)) (e : X.Emb Y) (x) :
    rk (rev (put W p.ten e x)) = rk (rev x) :=
  tint_put W p.ten (fun _ => ⟨_,g.rk_cyl _⟩) e (by rw [tint_read_size g hd]; exact mul_pos hd h) x

lemma tint_sp (x : S.pred U) : rk (rev (p.sp x)) = rk (rev x) := by
  rw [rk_rev,rk_rev,tint_read_size g hd,g.rk_sp,max_eq_left hd.le,← mul_sub]
  exact mul_div_mul_left _ _ hd.ne'

end

lemma eval_mass (h : ∀ a, 0 < S.mass (W (X.lab a))) : 0 < S.mass (X.eval W) := by
  induction X using Ctx.induction with
  | one => rw [Ctx.eval_one,S.mass_unit]; exact one_pos
  | leaf => exact h ()
  | pair _ _ u v =>
    rw [Ctx.eval_pair,S.mass_tensor]
    exact mul_pos (u (fun _ => h (.inl _))) (v (fun _ => h (.inr _)))

lemma tint_rect [S.Independent] (x : S.pred U) (y : S.pred V) :
    rk (rev (S.ten.cyl V x ⊔ S.ten.lcyl U y)) = rk (rev x) * rk (rev y) := by
  have r := rk_sup_add_rk_inf (S.ten.cyl V x) (S.ten.lcyl U y)
  have i : rk (S.ten.cyl V x ⊓ S.ten.lcyl U y) = _ := S.rk_rect x y
  have l : rk (S.ten.lcyl U y) = rk y * S.mass U :=
    (rank_iso _ (tBraid _ _) _).trans (S.rk_cyl ..)
  rw [i,l,S.rk_cyl] at r
  rw [rk_rev,rk_rev,rk_rev, S.rk_top,S.mass_tensor,S.rk_top,S.rk_top,div_mul_div_comm]
  congr 1
  linarith

lemma tint_indep [S.Independent] (i : (X.pair Y).Iso Z) (h : 0 < S.mass (Z.eval W))
    {x y}
    (hx : x ∈ Set.range (put W S.ten ((Ctx.Emb.inl ..).trans i.emb)))
    (hy : y ∈ Set.range (put W S.ten ((Ctx.Emb.inr ..).trans i.emb))) :
    rk (rev (x ⊔ y)) = rk (rev x) * rk (rev y) := by
  obtain ⟨_,rfl⟩ := hx
  obtain ⟨_,rfl⟩ := hy
  rw [tint_wire W _ h,tint_wire W _ h,put_trans,put_trans,← map_sup,tint_wire W _ h,
    put_left,put_right]
  exact tint_rect ..

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
