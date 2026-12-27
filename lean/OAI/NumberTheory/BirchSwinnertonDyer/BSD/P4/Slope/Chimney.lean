module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Perches

/-!

# Laurent passage via depth profiles

Two-stage cofinality argument. Inner: fix lower depth profile;
show snow of the tail by pro-limit of bands (upper depth goes
up). Outer: lower depth goes down, giving the full Laurent
system. At finite band stage apply devissage on the expansion
sequence of high profiles.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Slope
open SharedCat Rect P3.Stars

variable {n : ℕ} {K : Ridge n} {p : Cfg} {C : Type*} [Category* C] [Abelian C]
variable {r : Rate p}

open Wide
variable (Q : Quilt K p)

abbrev Quilt.read (s) (k : Line) := k (Q.root s)

structure Breath (r : Rate p) (v : p.V) (k : Line) : Prop where
  fee {s t} : s ≤ t → Q.read t k ≤ (r.fee (Q.star s) (Q.star t) v).edge (Q.read s k)

namespace Breath

variable {Q} {v : p.V} {k l m : Line}
  (x : Breath Q r v k) (y : Breath Q r v l) (z : Breath Q r v m)
  (P : Parade K C r) {s t : Q.Part}

section
include x y

lemma cost (h : s ≤ t) : r.Cost (Q.star s) (Q.star t) v
    (Q.read s k) (Q.read s l) (Q.read t k) (Q.read t l) :=
  ⟨(Q.stars.map (homOfLE h)).le, x.fee h, y.fee h⟩

lemma cost' (ml : m ≤ l) (h : s ≤ t) : r.Cost (Q.star s) (Q.star t) v
    (Q.read s k) (Q.read s l) (Q.read t k) (Q.read t m) :=
  ⟨(x.cost y h).le, x.fee h, (ml _).trans (y.fee h)⟩

end

@[instance_reducible]
def strip : Sweep Q C :=
  P.sweep Q (fun s => .band (Q.star s) v (Q.read s k) (Q.read s l))
    (fun u => Frame.Edge.scroll (x.cost y u.le).le ..)
    (fun i _ => (P.strong i).scroll_id ..)
    (fun i _ _ _ u a => (P.strong i).scroll_scroll
      (x.cost y u.le) (x.cost y a.le) (x.cost y (u.le.trans a.le)))

@[instance_reducible]
def roll (ml : m ≤ l) : (x.strip y P).pan ⟶ (x.strip z P).pan :=
  Sweep.map _ _ (fun i s => (P.raw.obj i).scroll (le_refl (Q.star s)) ..)
    (fun i _ _ u =>
      let a := x.cost' y ml u.le
      ((P.strong i).scroll_scroll (x.cost y u.le) (x.cost' y ml le_rfl) a).trans
        ((P.strong i).scroll_scroll (x.cost' y ml le_rfl) (x.cost z u.le) a).symm)
    (fun a _ => ((P.raw.map a).naturality (Frame.Edge.scroll le_rfl ..)).symm)

/-! ## Tail and its cone -/

variable (Q v) in
abbrev stage (i : Zig n) : Q.Part ⥤ Band C :=
  Q.stars ⋙ (P.x i).bl v

variable (v) in
abbrev warp {i j} (a : i ⟶ j) (s : Q.Part) :
    Band.Weave (P.link a).t ((stage Q v P i).obj s) ((stage Q v P j).obj s) :=
  (P.link a).weave v (Q.star s)

include x in
lemma allows (i) (u : s ⟶ t) :
    ((stage Q v P i).map u).Allows (Q.read s k) (Q.read t k) :=
  ((P.x i).bl_fits v (P.strong i) (Q.stars.map u)).allows (x.fee u.le)

open Band.Hom

@[instance_reducible]
def fog : Sweep Q (IP C) where
  row i :=
    let S := stage Q v P i
    ⟨fun s => (S.obj s).tail (Q.read s k),
     fun u => (S.map u).tailMap (x.allows P i u),
     fun s => (congr_tailMap (S.map_id s) _).trans
       ((tailMap_id le_rfl).trans ((S.obj s).tailTr_refl _)),
     fun u a => ((tailMap_tailMap _ _).trans
       (congr_tailMap (S.map_comp u a).symm _)).symm⟩
  jump a s := (warp v P a s).tail (Q.read s k)
  move a _ _ u := (warp v P a _).tail_nat (warp v P a _)
    _ _ (((P.link a).lvMap v).naturality (Q.stars.map u))
    (x.allows P _ u) (x.allows P _ u)

@[instance_reducible]
def trace (lk : l ≤ k) : (x.fog P).pan ⟶ (y.fog P).pan :=
  Sweep.map (x.fog P) (y.fog P)
    (fun i s => ((stage Q v P i).obj s).tailTr (lk _))
    (fun i _ _ u =>
      (tailMap_tr _ (x.allows P i u) (lk _)).trans
      (tr_tailMap _ (lk _) (y.allows P i u)).symm)
    (fun a s => ((warp v P a s).tail_tr (lk _)).symm)

@[instance_reducible]
def inject : (x.fog P).pan ⟶ (P.lv Q v).pan :=
  Sweep.map (x.fog P) (P.lv Q v) (fun i s => ((stage Q v P i).obj s).tailι _)
    (fun i _ _ u => (tailι_map _ (x.allows P i u)).symm)
    (fun a s => ((warp v P a s).tailι_laur _).symm)

include x y in
lemma touch (i) (u : s ⟶ t) :
    ((stage Q v P i).map u).app (x.allows P i u) (y.allows P i u) =
      ((x.strip y P).row i).map u :=
  (P.x i).bl_app v (P.strong i) (Q.stars.map u) (x.fee u.le) (y.fee u.le)

include x y in
lemma turn {i j} (a : i ⟶ j) (s) :
    (warp v P a s).bIP (Q.read s k) (Q.read s l) = IP.const.map ((x.strip y P).jump a s) :=
  (P.x i).hom_hereIP (P.x j) (P.raw.map a) (.band (Q.star s) ..)

@[instance_reducible]
def cut : (x.fog P).pan ⟶ (x.strip y P).pan.post IP.const :=
  Sweep.map (x.fog P) ((x.strip y P).post IP.const)
    (fun i s => ((stage Q v P i).obj s).tailπ _ _)
    (fun i _ _ u =>
      (tailMap_π _ (x.allows P i u) (y.allows P i u)).trans
        (_ ≫= IP.const.congr_map (x.touch y P i u)))
    (fun a s =>
      ((warp v P a s).tail_π _ _).trans (_ ≫= x.turn y P a s))

variable {d : ℕ} {e : ℤ}

theorem inner (h : Often (fun l => ∃ y : Breath Q r v l, Snow d e (x.strip y P).pan)) :
    Snow d e (x.fog P).pan := by
  have := h.filtered
  let I := {l // ∃ y : Breath Q r v l, Snow d e (x.strip y P).pan}
  let y (i : Iᵒᵖ) := i.unop.property.choose

  refine Snow.incoming (fun i => (x.strip (y i) P).pan)
    (fun f => x.roll (y _) (y _) P f.unop.le)
    (fun i => x.cut (y i) P) ?_ (fun i => i.unop.property.choose_spec)
  intro i s
  let t := (Q.lift i).obj s
  exact Slope.first (((stage Q v P i).obj t).isLimitTail (Q.read t k))
    (Often.rising _ (Q.root t)).op (h.high _)

variable (Q v) in
theorem outer (h : Often (fun k => ∃ x : Breath Q r v (-k),
    Often (fun l => ∃ y : Breath Q r v l, Snow d e (x.strip y P).pan))) :
    Snow d e (P.lv Q v).pan := by
  have := h.filtered
  let I := {k // ∃ x : Breath Q r v (-k),
    Often (fun l => ∃ y : Breath Q r v l, Snow d e (x.strip y P).pan)}
  let x (i : I) := i.property.choose
  refine Snow.of_colimit (fun i => ((x i).fog P).pan)
    (fun f => (x _).trace (x _) P (neg_le_neg f.le)) (fun i => (x i).inject P)
    ?_ (fun i => (x i).inner P i.property.choose_spec)
  intro i s
  let t := (Q.lift i).obj s
  exact Slope.last (((stage Q v P i).obj t).isColimitLaur)
    (Often.falling _ (Q.root t)) (h.low _)

end Breath

namespace Perch

variable {Q} {c : Line} {A B : Staff p} (X : Perch Q r c A) (Y : Perch Q r c B)
    (P : Parade K C r) (v : p.V)

/- Paid pole gives respiratory depth. -/
include X in
lemma breath : Breath Q r v (fun i => -A i v) where
  fee h := by
    simpa [Quilt.read, Toll.edge] using neg_le_neg ((X.trip h).pay v)

@[instance_reducible]
def expand : Y.pan P ⟶ ((Y.breath v).strip (X.breath v) P).pan :=
  Sweep.map (Y.sweep P) ((Y.breath v).strip (X.breath v) P)
    (fun i s => (P.raw.obj i).expand (Q.star s) _ _ v _ _ le_rfl)
    (fun i _ _ u =>
      ((P.strong i).expand_scroll (Y.trip u.le)
        ((Y.breath v).cost (X.breath v) u.le) le_rfl le_rfl).symm)
    (fun a _ => ((P.raw.map a).naturality (Frame.Edge.expand _ _ _ v _ _ le_rfl)).symm)

variable {v P} {m : ℤ}

lemma strip_snow (x : Snow 1 m (X.pan P)) (y : Snow 1 m (Y.pan P))
    (b : ∀ i, Bump v (A i) (B i)) :
    Snow 2 (m-1) ((Y.breath v).strip (X.breath v) P).pan :=
  x.quotient y (X.carry Y P le_rfl (fun i => (b i).le)) (X.expand Y P v)
    (fun {i} _ => (P.strong i).expand_ses (X.high _) (b _))

end Perch

variable (P : Parade K C r) (m : ℤ)

def Paid (c : Line) (A : Staff p) :=
  ∃ X : Perch Q r c A, Snow 1 m (X.pan P)

/-- Laurent reduction. k is a pole (lower depth −k), l a depth. -/
theorem chimney (v : p.V)
    (h : Often (fun k : Line => Often (fun l : Line =>
      ∃ c A B, Paid Q P m c A ∧ Paid Q P m c B ∧
        (∀ i, Bump v (A i) (B i)) ∧ (∀ i, A i v = -l i) ∧ (∀ i, B i v = k i)))) :
    Snow 2 (m-1) (P.lv Q v).pan := by
  refine Breath.outer Q v P (fun k₀ => ?_)
  obtain ⟨k, hk, w⟩ := h k₀
  have x : Breath Q r v (-k) := by
    obtain ⟨_, _, _, _, B, _, ⟨Y, _⟩, _, _, kb⟩ := w 0
    exact (show -k = fun i => -B i v from funext (by simp [kb])) ▸ Y.breath v
  refine ⟨k, hk, x, fun l₀ => ?_⟩
  obtain ⟨l, hl, c, A, B, ⟨X, s⟩, ⟨Y, t⟩, b, la, kb⟩ := w l₀
  have ek : k = fun i => B i v := (funext kb).symm
  have el : l = fun i => -A i v := funext (by simp [la])
  subst k
  subst l
  exact ⟨_, hl, X.breath v, X.strip_snow Y s t b⟩

end BSD.P4.Slope

end OAI.NumberTheory.BirchSwinnertonDyer
