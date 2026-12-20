module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Scene
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Placements

/-!
# Realizing the triple test on the logical host
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

open Split Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]
variable [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C]

variable {K L : Type} [MetricSpace K] [Group K] [Fintype L]
  {g : Grid K} {t : Tune g L}

variable {M : Contest C t} {I : Type} [LinearOrder I] {G : Web I t.d}
  {W : Arena M.input G} {η : ℝ} {S : Solution W η}

namespace Template
open Wing Tile Chart Word

variable (T : Template M S) (P : Stock S)

/-- First component on local wing/core of a vertex. -/
def near : (T.V * T.Y).End :=
  (Slot.right _ _).op ((Slot.ofEq (mul_assoc M.X T.F T.A)).op ((Slot.swap _ _).op T.d))

/-- Second component on the same core and an auxiliary wing. -/
def far : (T.V * T.Y).End :=
  (Slot.ofEq (mul_assoc ..).symm).op <|
    (Slot.left M.X _).op <|
    (Slot.ofEq (mul_assoc ..).symm).op <|
    (Slot.left T.F _).op T.d

def part₁ (f : (T.V * T.Y).End) : (T.V * T.V * T.H).End :=
  (Slot.ofEq (mul_assoc ..)).op <|
    (Slot.right _ T.Y).op <|
    (Slot.mid T.V T.V T.Y).op f

def part₂ (f : (T.V * T.Y).End) : (T.V * T.V * T.H).End :=
  (Slot.ofEq (mul_assoc ..).symm).op <|
    (Slot.left T.V _).op <|
    (Slot.ofEq (mul_assoc ..)).op <|
    (Slot.mid T.V T.Y T.Y).op f

def connector : (T.V * T.V * T.H).End :=
  (Slot.left _ _).op <| (Slot.amp _ T.F).op <|
    weighted M.p fun l => (S.q (M.k l)).val

def digit : Key → (T.V * T.V * T.H).End
  | some .x => T.part₁ T.near
  | some .y => T.part₁ T.far
  | some .r => T.part₂ T.near
  | some .s => T.part₂ T.far
  | none => T.connector

def test := g.encode T.digit

lemma near_plays (v c b) :
    (T.node P v ⋈ₒ T.fin P (aux c b)).Plays T.near (P.D v (here v)) := by
  unfold near node spec
  apply plays_right
  apply plays_assoc
  apply plays_swap
  exact T.plays_pair ..
  all_goals wt

lemma far_plays (v c b) :
    (T.node P v ⋈ₒ T.fin P (aux c b)).Plays T.far (P.D v (aux c b)) := by
  have d := T.node_fin P v c b
  unfold node spec at d
  unfold far node spec
  apply plays_assoc'
  apply plays_left
  apply plays_assoc'
  apply plays_left
  exact T.plays_pair ..
  all_goals wt

variable {T P}

lemma part₁_plays (a : Layout) {f z}
    (h : (T.node P a.v ⋈ₒ T.fin P (aux a.c false)).Plays f z) :
    (T.triple P a).Plays (T.part₁ f) z := by
  unfold triple adj part₁
  apply plays_assoc
  apply plays_right
  apply plays_mid
  exact h
  all_goals wt

lemma part₂_plays (a : Layout) {f z}
    (h : (T.node P a.u ⋈ₒ T.fin P (aux a.c true)).Plays f z) :
    (T.triple P a).Plays (T.part₂ f) z := by
  unfold triple adj part₂
  apply plays_assoc'
  apply plays_left
  apply plays_assoc
  apply plays_mid
  exact h
  all_goals wt

variable (T P)

lemma connector_base (c) :
    (T.adj P c).Plays
      ((Slot.amp _ T.F).op (weighted M.p fun l => (S.q (M.k l)).val))
      (P.connector c) := by
  have ne := P.pin_inj.ne (show aux c false ≠ aux c true by simp)
  have d := T.adj_sep P c
  unfold fin at d
  unfold adj fin
  apply plays_amp
  · unfold Stock.connector Input.digit weighted
    refine plays_sum (fun i _ => Plays.mul ?_ ?_)
    · exact plays_natCast ..
    · exact Contest.point_pair ne _
  all_goals wt

lemma connector_plays (a : Layout) :
    (T.triple P a).Plays T.connector (P.connector a.c) := by
  unfold connector triple
  exact plays_left (by wt) (T.connector_base ..)

lemma digit_plays (a : Layout) (i) :
    (T.triple P a).Plays (T.digit i) (P.digit a i) := by
  rcases i with _|i
  · exact T.connector_plays ..
  cases i
  · exact part₁_plays _ (T.near_plays ..)
  · exact part₁_plays _ (T.far_plays ..)
  · exact part₂_plays _ (T.near_plays ..)
  · exact part₂_plays _ (T.far_plays ..)

lemma plays_test (a : Layout) :
    (T.triple P a).Plays T.test (P.test a) := by
  unfold test Stock.test Grid.encode
  exact plays_sum fun i _ => (plays_natCast ..).mul (T.digit_plays ..)

def reverse (a : Layout) : Layout := ⟨a.u,a.v,a.ne.symm,a.c⟩

lemma plays_rev_test (a : Layout) :
    (T.triple P a).Plays ((Slot.revTest _ _).op T.test) (P.test (reverse a)) :=
  plays_rev (by wt) (by wt) (T.plays_test P (reverse a))

def l₁ : Layout := ⟨0,2,by decide,false⟩
def l₂ : Layout := ⟨1,2,by decide,true⟩

variable {T P}

lemma first {f z} (h : (T.triple P l₁).Plays f z) :
    (T.pair P).Plays ((Slot.test₁ _ _).op f) z :=
  plays_test₁ (by wt) (by wt) (by wt) (by wt) h

lemma second {f z} (h : (T.triple P l₂).Plays f z) :
    (T.pair P).Plays ((Slot.test₂ _ _).op f) z :=
  plays_test₂ (by wt) (by wt) (by wt) (by wt) h

lemma low_pair {f} {a b : Layout} (hη : 0 ≤ η) (ne : a.c ≠ b.c)
    (h : (T.triple P l₁).Plays f (P.test a)) (k : (T.triple P l₂).Plays f (P.test b)) :
    LowComm (25*η) T.V T.H f := by
  have e := (((first h).mul (second k)).sub ((second k).mul (first h))).rank
  have z := P.test_low hη ne
  rw [← T.pair_cut P, cm, e, Chart.mass_cut, ← mul_div_assoc] at z
  exact (div_le_div_iff_of_pos_right (T.pair P).word.pos).mp z

variable (T P)

include P in
lemma low (hη : 0 ≤ η) : LowComm (25*η) T.V T.H T.test :=
  low_pair hη (by decide) (T.plays_test P _) (T.plays_test P _)

include P in
lemma low_rev (hη : 0 ≤ η) : LowComm (25*η) T.V T.H ((Slot.revTest _ _).op T.test) :=
  low_pair hη (by decide) (T.plays_rev_test P _) (T.plays_rev_test P _)

end Template
end OAI.NumberTheory.BSD.RADCOM.C08.Approx
