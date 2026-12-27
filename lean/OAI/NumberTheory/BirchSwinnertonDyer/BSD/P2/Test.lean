module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Game
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Fuse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Close
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal

variable {A : Arith}

variable [Shifts A] {X : A.C} [Neutral X] {f : TimeAxis → Cut X}

structure Target (X : A.C) [Neutral X] where
  f : TimeAxis → Cut X
  act : Act f

structure Safe (f : TimeAxis → Cut X) (p : Profile) (e : ℝ) (F : Level) (h : ℝ) : Prop where
  pos : 0 < h
  height : ∃ c, 0 < c ∧ c < h ∧ ∀ x, p x ≤ c
  test (G : Germ) (z y x : TimeAxis) : 0 < p x → CloseTime F h (x * y * G.θ) z →
    ∀ b > 0, b ≤ 8 * h * z.R →
    dist (G.bar b (fun _ => f z)) (G.bar b (lo f y)) ≤ b * e

def Margin (f : TimeAxis → Cut X) (p : Profile) (e : ℝ) :=
  ∃ F h, Safe f p e F h

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CloseTime.right {F : Level} {x y : TimeAxis} {δ} (h : CloseTime F δ x y) (z : TimeAxis) :
    CloseTime F δ (x*z) (y*z) := by
  simpa using h.mul (CloseTime.refl (x := z) le_rfl)

section
variable [H.Good A] {F : Level} {e : ℝ}

private lemma skin (hf : Act f) (he : 0 < e) {s : ℝ} (hs : 0 < s)
    (near : ∀ u, CloseTime F s 1 u → dist (f 1) (f u) ≤ e/2) :
    ∃ d > 0, ∀ p : Profile, p.Within F 1 d → Margin f p e := by
  obtain ⟨δ,hδ,h⟩ := hf.match' _ (half_pos he)
  let d := min (s/3) (δ/16)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,fun p hp => ⟨F,2*d,by positivity,⟨d,hd,by linarith only [hd],hp.height⟩,
    fun G z y x hx hz b hb hle => ?_⟩⟩
  have le : b / z.R ≤ δ :=
    ((div_le_iff₀ z.R_pos).mpr hle).trans (by linarith only [show d ≤ δ / 16 from min_le_right ..])
  rw [← add_halves e, mul_add]
  refine (dist_triangle ..).trans (add_le_add (h _ _ _ hb le)
    (G.dist_bar_le hb.le (hf.cheap _).visible (hf.cheap _).visible fun n => ?_))
  let u := (z * G.θ⁻¹) * y⁻¹
  have c : CloseTime F (2*d) x u := by
    simpa using ((hz.right G.θ⁻¹).right y⁻¹)
  have x1 : CloseTime F d x 1 := ⟨hp.radius x hx.ne', hp.colour x hx.ne'⟩
  have l := near u ((x1.symm.trans c).mono le_rfl
    (by linarith only [show d ≤ s/3 from min_le_left ..]))
  have a := hf.isometry (hf.move u) (y * low n)
  rw [mul_one, ← mul_assoc, show u * y = _ from inv_mul_cancel_right ..] at a
  rw [dist_comm]
  exact a.le.trans l

lemma Act.thin (hf : Act f) (he : 0 < e) :
    ∃ F : Level, ∃ d > 0, ∀ p : Profile, p.Within F 1 d → Margin f p e := by
  obtain ⟨F,s,hs,h⟩ := CloseTime.exists_subset
    ((hf.continuous.tendsto 1) (Metric.ball_mem_nhds _ (half_pos he)))
  exact ⟨F,skin hf he hs fun u hu => (dist_comm ..).trans_le (le_of_lt (h hu))⟩

lemma Act.thin_level (hf : Act f) (lev : Function.FactorsThrough f F.resTime)
    (he : 0 < e) :
    ∃ d > 0, ∀ p : Profile, p.Within F 1 d → Margin f p e := by
  obtain ⟨_,s,hs,h⟩ := CloseTime.exists_subset
    ((hf.continuous.tendsto 1) (Metric.ball_mem_nhds _ (half_pos he)))
  refine skin hf he hs (fun u hu => ?_)
  let v : TimeAxis := ⟨u.t, 1⟩
  have eq : f u = f v := lev (TimeType.ext rfl hu.color.symm)
  rw [eq, dist_comm]
  exact le_of_lt (h (show CloseTime _ _ 1 v from ⟨hu.time,rfl⟩))

end

private lemma height (p : Profile) : ∃ c, 0 < c ∧ ∀ x, p x ≤ c := by
  obtain ⟨B,hB⟩ := p.bounded
  exact ⟨max B 1,lt_max_of_lt_right one_pos,
    fun x => (le_abs_self _).trans ((hB x).trans (le_max_left B 1))⟩

lemma Margin.clear (x : Cut X) (p : Profile) : Margin (fun _ => x) p 0 := by
  obtain ⟨c,hp,h⟩ := height p
  exact ⟨Classical.ofNonempty,c+1,by positivity,⟨c,hp,by simp,h⟩,by simp [lo_def]⟩

lemma Margin.trivial [H.Good A] (hf : Act f) (p : Profile) : Margin f p (mass X) := by
  obtain ⟨c,hp,h⟩ := height p
  exact ⟨Classical.ofNonempty,c+1,by positivity,⟨c,hp,by simp,h⟩,fun G z y _ _ _ _ hb _ =>
    G.dist_bar_le hb.le (fun _ => hf.visible z) (hf.cheap y).visible fun _ => by
      simpa using dist_le_size_top (f z) _⟩

structure Test (X : A.C) [Neutral X] where
  target : Target X
  p : Profile
  basic : p.Basic
  e : ℝ
  price : 0 ≤ e
  margin : Margin target.f p e

def prior {p : Profile} (hp : p.Basic) : Test X :=
  ⟨⟨_,Act.bot⟩,p,hp,0,le_rfl,Margin.clear _ _⟩

namespace Test

variable (t : Test X) (T : Tape A) (w : ℝ)

/-- Placement at y. -/
def rect (y : TimeAxis) :=
  box (T.kernel w (t.p.right y)) (t.target.f y)

def b := t.p.mu

lemma b_nn : 0 ≤ t.b := Profile.mu_nonneg t.basic.nonneg

def loss := t.b * t.e

lemma loss_nn : 0 ≤ t.loss := mul_nonneg t.b_nn t.price

open scoped Classical in
def radius := if ∀ z, t.target.f z = ⊥ then 0 else t.b

lemma rad : 0 ≤ t.radius ∧ t.radius ≤ t.b := by
  unfold radius
  split <;> simp [b_nn]

def charge (z : TimeAxis) : Cut X × ℝ≥0 := ⟨t.target.f z, t.b, t.b_nn⟩

lemma rect_act [H.Good A] [T.Good] : Act (t.rect T w) :=
  (Act.kernel T w t.basic.nonneg).pair t.target.act

end Test

variable (T : Tape A) (w : ℝ)

/-- A cut of solutions for some placement of a test list. -/
inductive Solution : List (Test X) → Cut (T.obj w ⊗ X) → Prop
  | nil : Solution [] ⊤
  | cons (t : Test X) (y : TimeAxis) {ts} {U} (h : Solution ts U) :
    Solution (t :: ts) (t.rect T w y ⊓ U)

variable {T w} {U V : Cut (T.obj w ⊗ X)} {ts us : List (Test X)}

lemma solution_append : Solution T w (ts ++ us) U ↔
    ∃ V W, Solution T w ts V ∧ Solution T w us W ∧ U = V ⊓ W := by
  induction ts generalizing U with
  | nil =>
    refine ⟨fun h => ⟨_,_,.nil,h,by simp⟩, ?_⟩
    rintro ⟨_,_,⟨⟩,h,rfl⟩
    simpa
  | cons t ts ih =>
    constructor
    · rintro k; cases k; rename_i y _ h
      obtain ⟨_,_,v,w,rfl⟩ := ih.mp h
      exact ⟨_,_,.cons _ y v,w,(inf_assoc ..).symm⟩
    · rintro ⟨_,_,k,w,rfl⟩
      cases k; rename_i y _ v
      rw [inf_assoc]
      exact .cons _ y (ih.mpr ⟨_,_,v,w,rfl⟩)

lemma Solution.append (h : Solution T w ts U) (k : Solution T w us V) :
    Solution T w (ts ++ us) (U ⊓ V) :=
  solution_append.mpr ⟨_,_,h,k,rfl⟩

lemma Solution.orbit [T.Good] [H.Good A] (h : Solution T w ts U) :
    ∃ f, Act f ∧ f 1 = U ∧ ∀ z, Solution T w ts (f z) := by
  induction h with
  | nil => exact ⟨_,Act.top,rfl,fun _ => .nil⟩
  | cons t y _ ih =>
    obtain ⟨f,hf,rfl,s⟩ := ih
    exact ⟨_, ((t.rect_act T w).move y).inf hf, by simp, fun z => .cons _ _ (s z)⟩

variable (ts us)

/-- List of charges. -/
def bill (z : TimeAxis) : Tilt (Cut X) := ts.map (·.charge z)

def loss := (ts.map Test.loss).sum

def variance := (ts.map (fun t => t.radius ^ 2)).sum

lemma loss_nn : 0 ≤ loss ts := by
  exact List.sum_nonneg (by simp [Test.loss_nn])

lemma var_nn : 0 ≤ variance ts := by
  exact List.sum_nonneg (by simp [sq_nonneg])

variable (t : Test X)

@[simp] lemma loss_nil : loss ([] : List (Test X)) = 0 := rfl
@[simp] lemma var_nil : variance ([] : List (Test X)) = 0 := rfl

@[simp] lemma loss_cons : loss (t::ts) = t.loss + loss ts := rfl
@[simp] lemma var_cons : variance (t::ts) = t.radius ^ 2 + variance ts := rfl

@[simp] lemma loss_append : loss (ts ++ us) = loss ts + loss us := by simp [loss]
@[simp] lemma var_append : variance (ts ++ us) = variance ts + variance us := by simp [variance]

@[simp] lemma bill_nil (z : TimeAxis) : bill ([] : List (Test X)) z = [] := rfl

@[simp] lemma bill_cons (z : TimeAxis) : bill (t::ts) z = t.charge z :: bill ts z := rfl

@[simp] lemma bill_append (z : TimeAxis) : bill (ts ++ us) z = bill ts z ++ bill us z :=
  List.map_append

@[simp] lemma toll_bill (z : TimeAxis) (U : Cut X) :
    toll (bill (t::ts) z) U = t.b * dirDist U (t.target.f z) + toll (bill ts z) U := by
  rw [bill_cons, toll_cons]; rfl

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
