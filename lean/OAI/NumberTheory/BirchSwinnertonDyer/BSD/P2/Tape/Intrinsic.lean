module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Build
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.K10.Far.Magnet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Lsc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap

/-!
# Translation package and intrinsic core

We prove that the germ condition is intrinsic and deliver all
the translation conclusions for use outside the sections argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Filter Topology

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal

variable {A : Arith}


variable [Shifts A] [H.Good A] {X Y : A.C} [Neutral X] [Neutral Y]
variable (T : Tape A) [T.Good] {f : TimeAxis → Cut X}

omit [H.Good A] in
private lemma codim {p : Profile} (hp : 0 ≤ p) {w : ℝ} (hw : p.mu ≤ w) (z) :
    mass (T.obj w) - size (T.kernel w (p.right z)) = p.mu := by
  rw [T.mass_obj, T.size_kernel w ((Profile.right_nonneg ..).mpr hp), Profile.mu_right,
    posPart_eq_self.mpr ((Profile.mu_nonneg hp).trans hw),
    posPart_eq_self.mpr (sub_nonneg.mpr hw)]
  ring

private lemma read (h : T.Photograph f) : Act f := by
  refine Act.unwrap (fun y => ?_) (fun ε he => ?_)
  · refine Free.toCheap ⟨fun _ => (h.scale _).1,?_⟩
    change Tendsto (fun n => cutDeg (f (y * low n))) _ _
    rw [show (fun n => cutDeg (f (y * low n))) = _ from funext fun n => (h.scale _).2]
    simpa using (low_rate y).mul_const (cutDeg (f 1))
  · obtain ⟨w,p,U,hp,pos,le,c,d⟩ := h.resolve ε he
    have a := Act.kernel T w hp
    exact ⟨_,inferInstance,_,_,_,a,pos,codim T hp le,(a.tensor Act.top).sup (Act.clear c),d⟩

private lemma final_slope {x : Cut X} (hx : Rational x) {δ m : ℝ} (hd : 0 < δ) (hm : 0 ≤ m) :
    ∃ w, m ≤ w ∧ m * (size x - δ) ≤ Hcut x w - Hcut x (w - m) := by
  obtain ⟨u,hu,p⟩ : ∃ u, 0 < u ∧ -cutDeg x ≤ u * δ := by
    exact ⟨max 1 (-cutDeg x / δ),by positivity,(div_le_iff₀ hd).mp (le_max_right ..)⟩
  refine ⟨u+m,by linarith,?_⟩
  rw [add_sub_cancel_right, ← plain_cap, ← plain_cap]
  let g := offer (X := X) 1 []
  let y := g.great (Arena.cap x) u
  have win : g.Wins _ u y := Game.wins_great ..
  have sz : size x - δ ≤ size y := by
    have h := (g.score_le (Arena.allows_cap hx le_rfl) u).trans_eq win.eq.symm
    simp [g,offer_score] at h
    apply le_of_mul_le_mul_left _ hu
    linarith [cutDeg_nonpos y]
  refine (mul_le_mul_of_nonneg_left sz hm).trans ?_
  have s := g.score_le win.toAllows (u+m)
  rw [Game.score_add,win.eq] at s
  exact le_sub_iff_add_le'.mpr s

private lemma write (t : Target X) (hr : Rational (t.f 1)) : T.Photograph t.f := by
  refine ⟨t.act.exact_degree T hr, fun ε he => ?_⟩
  have d : 0 < ε / 3 := by positivity
  obtain ⟨F,u,hu,m⟩ := t.act.thin d
  have : (Lens.focus T 1 1 F).NeBot := Lens.focus_ne _ _ _ one_pos
  obtain ⟨q,hq⟩ := (Lens.near (T := T) (w := 1) (z := 1) (F := F) hu).exists
  let p := q.p
  have hp : p.Basic := q.lsc.toBasic
  have pos : 0 < p.mu := q.pos
  obtain ⟨w,le,s⟩ := final_slope hr d pos.le
  refine ⟨w,p,_,hp.nonneg,pos,le,t.clear T w,fun z => ?_⟩
  let k := T.kernel w (p.right z)
  let B := box k (t.f z)
  let K := cylL k X
  let U := t.sectionCut T w
  change dist B (K ⊔ U) ≤ _
  rw [sup_comm]
  have l : dirDist (U ⊔ K) B ≤ p.mu * (ε/3) := by
    rw [dirDist_sup_of_le _ (show K ≤ B from le_sup_left)]
    exact t.leak T w hp d.le (m p hq) z
  have a : size (U ⊓ K) = Hcut (t.f 1) (w-p.mu) := by
    simpa using t.prior_size T w (hp.right z)
  have b : size B = size K + p.mu * size (t.f 1) := by
    have c : mass (T.obj w) - size k = p.mu := codim T hp.nonneg le z
    rw [box_size, t.act.rank z, show size K = size k * mass X by simp [K,cylL], ← c]
    ring
  rw [dirDist] at l
  rw [dist_eq_dirDist_add, dirDist, dirDist, inf_comm B]
  linarith only [l,a,b,s,size_inf_add_size_sup U K, show size U = _ from t.rank T w]

lemma intrinsic :
    f ∈ closure {g | T.Photograph g} ↔ Act f :=
  ⟨fun h => (closure_minimal (fun _ => read T) Act.closed) h, fun h =>
    closure_mono (s := {x | Act x ∧ Rational (x 1)}) (fun _ ⟨a,r⟩ => write T ⟨_,a⟩ r) (h.density T)⟩

end BSD.P2.Tape.K10.Far

namespace BSD.P2.Tape
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat K10.Far

variable {A : Arith} [Shifts A] [H.Good A] {T : Tape A} [T.Good] {F : Level}
variable {X Y : A.C} [Neutral X] [Neutral Y] {f g : TimeAxis → Cut X} {s t : Cut X}

lemma Orbit.act (h : T.Orbit F s f) : Act f :=
  (intrinsic T).mp h.core_family

lemma orbit (a : Act f) (one : f 1 = s) (fac : Function.FactorsThrough f F.resTime) :
    T.Orbit F s f := ⟨one,fac,(intrinsic T).mpr a⟩

private lemma translation_aux (T : Tape A) [T.Good] (F : Level) (X : A.C) [Neutral X] :
    T.Translation F X where
  continuous h := h.act.continuous
  move h z := orbit (h.act.move z) (by simp) fun _ _ e => h.factors (by rw [map_mul,map_mul,e])
  isometry h g z := (h.act.isometry g.act z).trans (by rw [h.one,g.one])
  degree h r z := by
    rw [← h.one] at r ⊢
    exact h.act.exact_degree T r z
  clear h := orbit (Act.clear h) rfl fun _ _ _ => rfl
  inf h g := orbit (h.act.inf g.act) (by rw [h.one,g.one])
    fun _ _ e => congrArg₂ _ (h.factors e) (g.factors e)
  sup h g := orbit (h.act.sup g.act) (by rw [h.one,g.one])
    fun _ _ e => congrArg₂ _ (h.factors e) (g.factors e)
  tensor h g := orbit (h.act.tensor g.act) (by rw [h.one,g.one])
    fun _ _ e => congrArg₂ _ (h.factors e) (g.factors e)
  push u _ _ h := orbit (h.act.push u) (congrArg _ h.one) fun _ _ e => congrArg _ (h.factors e)
  pull u _ _ h := orbit (h.act.pull u) (congrArg _ h.one) fun _ _ e => congrArg _ (h.factors e)
  uncyl := by
    intro Y _ s f h pos
    have inj : Function.Injective (cylR Y (Y := X)) := by
      intro x y e
      have g := dist_box_right (⊥ : Cut Y) x y
      rw [bot_box,bot_box] at g
      change dist (cylR Y x) (cylR Y y) = _ at g
      rw [e,dist_self,size_bot,sub_zero] at g
      exact dist_eq_zero.mp ((mul_eq_zero.mp g.symm).resolve_left pos.ne')
    exact orbit (h.act.uncyl pos) (inj h.one) (fun _ _ e => inj (h.factors e))
  optimize := by
    intro s t f g hf hg hr le r
    rw [← hf.one] at hr le ⊢
    rw [← hg.one] at le ⊢
    let a z : Arena X := ⟨f z,g z,dirDist_eq_zero.mp (by
      rw [hf.act.dir hg.act]; exact dirDist_eq_zero.mpr le), (hf.act.exact_degree T hr z).1⟩
    obtain ⟨e,h,k⟩ := Act.optimize T a hf.act hg.act r
    have R {x y} (p : F.resTime x = F.resTime y) : x.R = y.R := by simpa using congrArg TimeType.R p
    refine ⟨e,orbit h (by simp) ?_,orbit k (by simp) ?_⟩
    all_goals
      intro x y p
      simp [hf.factors p,hg.factors p,R p]

theorem deliver (T : Tape A) [T.Good] (F : Level) : T.Translations F where
  translation := translation_aux T F
  kernel w _ hp hF := orbit (Act.kernel T w hp) (by simp) fun _ _ e =>
    congrArg _ (by ext; simp; apply hF; simp [e])

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
