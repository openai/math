module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Front

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.Bound BSD.Depth BSD.Depth.DSeq

universe v u₀
variable {C : Type u₀} [Category.{v} C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [BSD.IsTopCat C]

-- Uniform assumptions in a family of results (even for simple helpers).

variable {V : Type}

namespace BSD.P4.Wide
open Laurent

/-! ## Epic splittings on Γ and Y

On Γ we lift via high sections and low Laurent prefix.
On Y we simply lift via the Laurent splitting.
-/

namespace Epic
section

variable {X W Z : Wide V C} {f : X ⟶ W} {g : W ⟶ Z}
  {c : X.Coords} {d : W.Coords} {p : Z.Coords} {s : Finset V} {a : Pole V}
variable (e : Epic g) (G : W.Frame) (H : Z.Frame) (N : Model d s a) (L : Model p s a)

/-- Least integral pole for lifting (at least the target head). -/
def span : ℤ :=
  max L.H ⌈(e.ceil - deg (fill s a 0)) / s.card⌉

lemma span_le_iff (k : ℤ) :
    e.span L ≤ k ↔ L.H ≤ k ∧ e.ceil ≤ deg (fill s a k) := by
  have h : 0 < (s.card:ℝ) := by exact_mod_cast L.nonempty.card_pos
  rw [span,max_le_iff,Int.ceil_le,div_le_iff₀' h,deg_fill s a (k:ℝ),sub_le_iff_le_add']

lemma span_ge : L.H ≤ e.span L := le_max_left ..

lemma span_pos : 0 < e.span L := L.pos.trans_le (e.span_ge L)

/-- Estimate using the gap of thresholds. -/
lemma span_upper : e.span L ≤ L.H + ⌈e.ceil - Z.ceil⌉ := by
  set j := ⌈e.ceil - Z.ceil⌉
  have hj : 0 ≤ j := Int.ceil_nonneg (sub_nonneg.mpr e.y)
  have hj' : (j:ℝ) ≤ s.card * (j:ℝ) := le_mul_of_one_le_left
    (by exact_mod_cast hj) (by exact_mod_cast L.nonempty.card_pos)
  refine (e.span_le_iff L _).mpr ⟨by omega, ?_⟩
  have k : Z.ceil ≤ deg (fill s a L.H) := L.high
  rw [deg_fill] at k
  rw [deg_fill,Int.cast_add,mul_add]
  have : e.ceil - Z.ceil ≤ j := Int.le_ceil _
  linarith

abbrev pole : Pole V := fill s a (e.span L)

lemma threshold : e.ceil ≤ deg (e.pole L) := ((e.span_le_iff L _).mp le_rfl).2

lemma high₁ : W.High (e.pole L) := e.x.trans (e.threshold L)
lemma high₂ : Z.High (e.pole L) := e.y.trans (e.threshold L)

variable [Nontrivial V]

abbrev step := N.frontStep L G H (e.high₁ L) (e.high₂ L) e.fits

abbrev leftSplit : SplitEpi (e.step G H N L).a :=
  (e.split (e.threshold L)).map (coreFunctor C)

abbrev rightSplit : SplitEpi (e.step G H N L).d :=
  frontEpic (-(e.span L)) (e.LA G H d p s) e.fits.LA_drop

def Γ : SplitEpi (N.actΓ L g) :=
  (e.step G H N L).epic (e.leftSplit G H N L) (e.rightSplit G H N L)

theorem Γ_fringe : (e.Γ G H N L).section_.Fringe (e.span L) :=
  L.fringe_of_low N (e.span_ge L)
    ((e.step G H N L).epic_p (e.leftSplit G H N L) (e.rightSplit G H N L))
    ((e.LA_drop G H d p s).front (-(e.span L)))

def Y : SplitEpi (N.actY L g) :=
  Splitting.finishEpic N.proj L.splitting.right (e.LA G H d p s)
    (N.proj_actY L ((e.fits.refl _).off _))

theorem Y_section :
    (e.Y G H N L).section_ = L.sec ≫ (e.LA G H d p s).section_ ≫ N.proj :=
  rfl

theorem Y_fringe : (e.Y G H N L).section_.Fringe N.H :=
  N.fringe_Y N.pos.le fun k hk =>
    (L.sec_allows (N.pos.trans_le hk)).comp
      (((e.LA_drop G H d p s).allows (l:=k) (by simp)).comp (N.proj_allows hk))

end

namespace Tame

variable {T : TameSys C} [T.Law] {h : V → ℝ} {I : Type} {u : I → ℝ}
  {X W Z : I → Wide V C} {f : ∀ i, X i ⟶ W i} {g : ∀ i, W i ⟶ Z i}
  {F : ∀ i, (X i).Frame} {G : ∀ i, (W i).Frame} {H : ∀ i, (Z i).Frame}
  {c : ∀ i, (X i).Coords} {d : ∀ i, (W i).Coords} {p : ∀ i, (Z i).Coords}
  {s : I → Finset V} {a : I → Pole V}
  {M : ∀ i, Model (c i) (s i) (a i)}
  {N : ∀ i, Model (d i) (s i) (a i)}
  {L : ∀ i, Model (p i) (s i) (a i)}
variable {e : ∀ i, Epic (g i)} (he : Epic.Tame T h u e)
  (hG : Frame.Tame T h u G)
  (hH : Frame.Tame T h u H)
  (hN : Model.Tame T h u N)
  (hL : Model.Tame T h u L)
include he hL

lemma span : Moderate u (fun i => (e i).span (L i)) :=
  (hL.mH.int_add ((he.here.ceil.sub hL.obj.here.ceil).ceil)).of_le'
    (fun i => by rw [abs_of_pos (by exact_mod_cast (e i).span_pos (L i))]
                 exact_mod_cast (e i).span_upper (L i))

variable [Nontrivial V]
include hG hH hN

theorem Γ (hg : MapTame T h u g) :
    DSeq.Tame T u (fun i => ((e i).Γ (G i) (H i) (N i) (L i)).section_) := by
  have mp := hL.fill (he.span hL)
  exact (hN.frontStep hL hG hH hg mp
      (fun i => (e i).high₁ _) (fun i => (e i).high₂ _) (fun i => (e i).fits)).epic
    (A:=fun i => (e i).leftSplit (G i) (H i) (N i) (L i))
    (D:=fun i => (e i).rightSplit (G i) (H i) (N i) (L i))
    (.coreMap (hL.obj.here.E mp (fun i => (e i).high₂ _))
      (hN.obj.here.E mp (fun i => (e i).high₁ _))
      (he.here.split mp (fun i => (e i).threshold _)))
    ((he.LA hG hH hN.coords hL.coords hg hN.ms).front (fun i => -((e i).span (L i))))

theorem Y (hg : MapTame T h u g) :
    DSeq.Tame T u (fun i => ((e i).Y (G i) (H i) (N i) (L i)).section_) :=
  hL.sec.comp ((he.LA hG hH hN.coords hL.coords hg hN.ms).comp hN.proj)

end Tame
end Epic

/-! ## Split exactness at Γ and Y

* On Γ split by aligning the rows of the same grid.
* On Y split by solving for the third column.
* Eventual strictness is measured by a fringe threshold no bigger
  than the largest model head.
-/

variable [Nontrivial V]
namespace ESES
section
variable {X W Z : Wide V C} {f : X ⟶ W} {g : W ⟶ Z}
  {c : X.Coords} {d : W.Coords} {p : Z.Coords} {s : Finset V} {a : Pole V}
variable (e : ESES f g) (F : X.Frame) (G : W.Frame) (H : Z.Frame)
  (M : Model c s a) (N : Model d s a) (L : Model p s a)

abbrev size := max M.H (max N.H L.H)

section
omit [Nontrivial V]

lemma size₁ [Nontrivial V] {X W Z : Wide V C}
    {c : X.Coords} {d : W.Coords} {p : Z.Coords} {s : Finset V} {a : Pole V}
    (M : Model c s a) (N : Model d s a) (L : Model p s a) :
    M.H ≤ size M N L := le_max_left ..

lemma size₂ [Nontrivial V] {X W Z : Wide V C}
    {c : X.Coords} {d : W.Coords} {p : Z.Coords} {s : Finset V} {a : Pole V}
    (M : Model c s a) (N : Model d s a) (L : Model p s a) :
    N.H ≤ size M N L := le_max_of_le_right (le_max_left ..)

lemma size₃ [Nontrivial V] {X W Z : Wide V C}
    {c : X.Coords} {d : W.Coords} {p : Z.Coords} {s : Finset V} {a : Pole V}
    (M : Model c s a) (N : Model d s a) (L : Model p s a) :
    L.H ≤ size M N L := le_max_of_le_right (le_max_right ..)

end

abbrev pole : Pole V := fill s a (size M N L)
lemma high₁ : X.High (pole M N L) := M.high_int (size₁ M N L)
lemma high₂ : W.High (pole M N L) := N.high_int (size₂ M N L)
lemma high₃ : Z.High (pole M N L) := L.high_int (size₃ M N L)

abbrev step₁ := M.frontStep N F G (high₁ M N L) (high₂ M N L) e.first
abbrev step₂ := N.frontStep L G H (high₂ M N L) (high₃ M N L) e.second

local notation "r" => e.step₁ F G M N L
local notation "q" => e.step₂ G H M N L

abbrev leftSplit : Splitting (Triple.Step.a r) (Triple.Step.a q) :=
  (e.full F G H (high₁ M N L) (high₂ M N L) (high₃ M N L)).map (coreFunctor C)

abbrev rightSplit : Splitting (Triple.Step.d r) (Triple.Step.d q) :=
  frontSES _ (e.LA F G H c d p s)
    e.first.LA_drop e.second.LA_drop (e.LA_r_drop ..) (e.LA_s_drop ..)

lemma step_zero : (r).b ≫ (q).b = 0 := by
  change M.actΓ N f ≫ N.actΓ L g = 0
  rw [M.actΓ_comp N L ((e.first.refl a).off _), e.zero, M.actΓ_zero]

local notation "z" => e.step_zero F G H M N L
local notation "AA" => e.leftSplit F G H M N L
local notation "DD" => e.rightSplit F G H M N L

def Γ : Splitting (M.actΓ N f) (N.actΓ L g) := (r).ses q z AA DD

theorem Γ_s_fringe :
    (e.Γ F G H M N L).s.Fringe (max M.H (max N.H L.H)) :=
  L.fringe_of_low N (size₃ M N L) ((r).ses_s_p q z AA DD)
    ((e.LA_s_drop F G H c d p s).front _)

theorem Γ_r_fringe :
    (e.Γ F G H M N L).r.Fringe (max M.H (max N.H L.H)) :=
  N.fringe_of_low M (size₂ M N L) ((r).ses_r_p q z AA DD)
    ((e.LA_r_drop F G H c d p s).front _)

open Splitting

def Y : Splitting (M.actY N f) (N.actY L g) :=
  have h := (e.first.refl a).off s
  have i := (e.second.refl a).off s
  let A := e.Γ F G H M N L
  let B := e.LA F G H c d p s
  have hf := (M.actΓ_incl N h).symm
  have hg := (N.actΓ_incl L i).symm
  let t := align₁ M.splitting N.splitting A hf
  let u := align₂ N.splitting L.splitting A.right hg
  have α := aligned₁ M.splitting N.splitting L.splitting A B.zero hf hg (M.proj_actY N h)
  have β := aligned₂ N.splitting L.splitting A.right hg (N.proj_actY L i)
  B.retract t.s u.s L.sec M.proj N.proj L.proj t.s_p u.s_p L.sec_proj
    α.s.symm β.s.symm α.p β.p

lemma Y_r :
    (e.Y F G H M N L).r =
    (N.sec - N.sec ≫
      (N.ret + (g.LA d p s ≫ L.ret - N.ret ≫ N.actΓ L g) ≫ (e.Γ F G H M N L).s) ≫ N.incl)
      ≫ (e.LA F G H c d p s).r ≫ M.proj :=
  rfl

lemma Y_s :
    (e.Y F G H M N L).s = (e.epic.Y G H N L).section_ := rfl

theorem Y_s_fringe :
    (e.Y F G H M N L).s.Fringe (max M.H (max N.H L.H)) :=
  (e.epic.Y_fringe G H N L).mono (le_max_of_le_right (le_max_left ..))

theorem Y_r_fringe :
    (e.Y F G H M N L).r.Fringe (max M.H (max N.H L.H)) := by
  set k := max M.H (max N.H L.H)
  have n : N.H ≤ k := le_max_of_le_right (le_max_left ..)
  have l : L.H ≤ k := le_max_of_le_right (le_max_right ..)
  rw [Y_r]
  have i : (e.LA F G H c d p s).r.Fringe k := (e.LA_r_drop ..).fringe
  have t := N.ret_fringe.mono n
  have u := N.sec_fringe.mono n
  have v := t.add ((((e.second.LA_drop (c:=d) (d:=p)).fringe.comp (L.ret_fringe.mono l)).sub
      (t.comp ((N.actΓ_fringe L e.second).mono n))).comp (e.Γ_s_fringe F G H M N L))
  exact (u.sub (u.comp (v.comp (N.incl_fringe.mono n)))).comp
    (i.comp (M.proj_fringe.mono (le_max_left ..)))

end

namespace Tame

variable {T : TameSys C} [T.Law] {h : V → ℝ} {I : Type} {u : I → ℝ}
  {X W Z : I → Wide V C} {f : ∀ i, X i ⟶ W i} {g : ∀ i, W i ⟶ Z i}
  {F : ∀ i, (X i).Frame} {G : ∀ i, (W i).Frame} {H : ∀ i, (Z i).Frame}
  {c : ∀ i, (X i).Coords} {d : ∀ i, (W i).Coords} {p : ∀ i, (Z i).Coords}
  {s : I → Finset V} {a : I → Pole V}
  {M : ∀ i, Model (c i) (s i) (a i)}
  {N : ∀ i, Model (d i) (s i) (a i)}
  {L : ∀ i, Model (p i) (s i) (a i)}
variable {e : ∀ i, ESES (f i) (g i)} (he : ESES.Tame T h u e)
  (hF : Frame.Tame T h u F)
  (hG : Frame.Tame T h u G)
  (hH : Frame.Tame T h u H)
  (hM : Model.Tame T h u M)
  (hN : Model.Tame T h u N)
  (hL : Model.Tame T h u L)
  (hf : MapTame T h u f)
  (hg : MapTame T h u g)
include he hF hG hH hf hg

include hM hN hL

theorem Γ : Splitting.HasLiteral T u
    (fun i => (e i).Γ (F i) (G i) (H i) (M i) (N i) (L i)) := by
  have x := fun i => high₁ (M i) (N i) (L i)
  have y := fun i => high₂ (M i) (N i) (L i)
  have z := fun i => high₃ (M i) (N i) (L i)
  have k : Moderate u (fun i => size (M i) (N i) (L i)) :=
    hM.mH.int_max (hN.mH.int_max hL.mH)
  have mp := hL.fill k
  have i := hM.frontStep hN hF hG hf mp x y (fun j => (e j).first)
  have j := hN.frontStep hL hG hH hg mp y z (fun j => (e j).second)
  have b := he.full hF hG hH hf hg mp x y z
  have t := he.LA hF hG hH hM.coords hN.coords hL.coords hf hg hM.ms
  exact i.ses j (fun i => (e i).step_zero (F i) (G i) (H i) (M i) (N i) (L i))
    (A:=fun i => (e i).leftSplit (F i) (G i) (H i) (M i) (N i) (L i))
    (D:=fun i => (e i).rightSplit (F i) (G i) (H i) (M i) (N i) (L i))
    ⟨.coreMap (hN.obj.here.E mp y) (hM.obj.here.E mp x) b.r,
     .coreMap (hL.obj.here.E mp z) (hN.obj.here.E mp y) b.s⟩
    ⟨t.r.front _, t.s.front _⟩

theorem Y : Splitting.HasLiteral T u
    (fun i => (e i).Y (F i) (G i) (H i) (M i) (N i) (L i)) :=
  have v := (he.Γ hF hG hH hM hN hL hf hg).s
  have r := (he.LA hF hG hH hM.coords hN.coords hL.coords hf hg hN.ms).r
  have b := hg.LA hN.coords hL.coords hN.ms (.one ..) (fun i => (e i).second)
  have n := hN.actΓ hL hg (.one ..) (fun i => (e i).second)
  have R := hN.ret.add (((b.comp hL.ret).sub (hN.ret.comp n)).comp v)
  ⟨(hN.sec.sub (hN.sec.comp (R.comp hN.incl))).comp (r.comp hM.proj),
   he.epic.Y hG hH hN hL hg⟩

end Tame
end ESES
end BSD.P4.Wide

end OAI.NumberTheory.BirchSwinnertonDyer
