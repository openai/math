module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Contract

/-!
# Negative launches

Support and symmetry of launch contracts when supplying also
the conjugate launching data on the negative labels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Place
open scoped ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} {a : Atlas b} {j : Jar b} {s : Show j}

namespace Stem

def flip (k : Stem a) : Stem a := (k.c,k.r,-k.x)

variable (k : Stem a)

lemma flip_flip : k.flip.flip = k := by simp [flip, c, r, x]

lemma page_flip : k.flip.page = -k.page := map_neg _ _

lemma code_flip : k.flip.code = -k.code := by
  rw [code, page_flip, map_neg]; rfl

lemma word_flip : k.flip.word = -k.word := by
  rw [word, code_flip, page_flip, map_neg]; rfl

lemma bill_flip : k.flip.bill = -k.bill := by
  rw [bill, page_flip, map_neg]; rfl

lemma shift_flip (q : Shear b.page) (n : K) :
    k.flip.shift q n = (k.shift q n).flip :=
  Prod.ext rfl (Prod.ext rfl (map_neg _ _))

end Stem

variable {w : Widths}

namespace Spark

lemma toll_neg (pr : Program a) (r) (x) : toll pr r (-x) = -toll pr r x := by
  unfold toll; split; rfl; exact (neg_zero).symm

lemma Fit.flip {pr : Program a} {g c r x} (h : Fit pr g w c r x) :
    Fit pr g w c r (-x) :=
  { h with
    ne := neg_ne_zero.mpr h.ne
    visible := fun i hi => neg_eq_zero.mpr (h.visible i hi)
    budget := h.budget.neg
    timely := fun d e => (h.timely d e).neg }

lemma Shape.flip {pad pulse freq f} (h : Shape b pad pulse w freq f) :
    Shape b pad pulse w (-freq) (star f) where
  hol u := by
    have e : slow (star f) (-freq) = fun z => star (slow f freq z) := by
      funext z i
      change KC.wave (-((-freq) * _)) * _ = conj (KC.wave _ * _)
      rw [map_mul, KC.conj_wave, neg_mul]
      rfl
    rw [e]
    exact (h.hol u).linear (starLinearEquiv K).toLinearMap
  support u ne := h.support u (fun e => ne (show star (f u) = 0 by rw [e,star_zero]))
  period u v t hv := congrArg star (h.period u v t hv)

end Spark

namespace Kick

def flip (F : Kick a) : Kick a := fun k => star (F k.flip)

lemma flip_apply (F : Kick a) (k u i) : F.flip k u i = conj (F k.flip u i) := rfl

lemma flip_flip (F : Kick a) : F.flip.flip = F := by
  funext k
  rw [flip,flip, Stem.flip_flip, star_star]

lemma flip_add (F G : Kick a) : (F+G).flip = F.flip + G.flip := funext fun _ => star_add ..

lemma flip_smul (z : KC) (F : Kick a) : (z • F).flip = conj z • F.flip :=
  funext fun k => star_smul z (F k.flip)

lemma flip_smul_k (z : K) (F : Kick a) : (z • F).flip = z • F.flip :=
  funext fun k => star_smul z (F k.flip)

def flipLinear : Kick a →ₗ[K] Kick a where
  toFun := flip
  map_add' := flip_add
  map_smul' := flip_smul_k

variable {F G : Kick a}

lemma flip_ne {k} : F.flip k ≠ 0 ↔ F k.flip ≠ 0 :=
  not_congr star_eq_zero

lemma flip_pair : F.flip = G ↔ F.Pair G := by
  constructor
  · rintro rfl c r x u i
    simp only [flip_apply, Stem.flip, Stem.x, neg_neg]
  · intro h
    funext ⟨c,r,x⟩ u i
    simpa only [neg_neg] using! h c r (-x) u i

lemma pair_add_flip (F : Kick a) : (F+F.flip).Pair (F+F.flip) :=
  flip_pair.mp (by rw [flip_add, flip_flip, add_comm])

lemma SetUp.flip {pr : Program a} {g} (h : SetUp pr g w F) :
    SetUp pr g w F.flip where
  fit {c r x} ne := by
    simpa only [neg_neg] using (h.fit (c:=c) (r:=r) (x := -x) (flip_ne.mp ne)).flip
  shape c r x := by
    simpa only [Spark.toll_neg, neg_neg] using! (h.shape c r (-x)).flip
  lift := by
    let s : Set (Stem a × KV 4) := {z | ∀ i, IntK (z.1.2.2 i)}
    let φ (z : Stem a × KV 4) := (z.1.flip,z.2)
    have l : LiftsOn φ s := .pair (.pair LiftsOn.id.fst.fst
      (.pair LiftsOn.id.fst.snd.fst LiftsOn.id.fst.snd.snd.neg)) LiftsOn.id.snd
    exact .pi fun i => ((h.lift.comp l (fun _ z i => (z i).neg)).apply i).conj

end Kick

variable {F : Kick j.a}

lemma Sample.flip (h : Sample j F) : Sample j F.flip := by
  intro k u q i hy hk hv
  have v := (h k.flip u q i hy (fun i => (hk i).neg)
    (fun i hn => neg_eq_zero.mpr (hv i hn))).conj
  simpa only [Stem.word_flip, Stem.shift_flip, map_neg, map_mul, KC.conj_wave,
    neg_div, mul_neg, neg_neg, Kick.flip_apply] using v

namespace Show

private lemma cellared_neg {t : Target b.page} {σ l} (h : Cellared t σ l) :
    Cellared t σ (-l) where
  raw := by
    obtain ⟨k,hk,ht⟩ := h.raw
    refine ⟨-k, ?_, ?_⟩
    · rw [map_neg, ← hk]; rfl
    · rw [mul_neg,map_neg, ← ht]; rfl
  other ne := neg_eq_zero.mpr (h.other ne)
  code r := by
    change -(l.1.1 _ _) = σ * -(l.1.1 _ _)
    rw [mul_neg, h.code]

private lemma lit_neg {x g} (h : s.LitUp x g) : s.LitUp x (-g) :=
  ⟨fun _ nz => h.soft _ (fun e => nz (neg_eq_zero.mpr e)),
   fun _ nz => h.hard _ (fun e => nz (neg_eq_zero.mpr e))⟩

lemma Fare.flip {k} (h : s.Fare w k) : s.Fare w k.flip where
  budget := by
    rw [Stem.word_flip]
    exact fun i => (h.budget i).neg
  cellar := by
    rw [Stem.word_flip]
    exact fun _ _ e => cellared_neg (h.cellar e)
  light sh mem := by
    rw [Stem.word_flip]
    exact lit_neg (h.light sh mem)
  bill := by rw [Stem.bill_flip, neg_mul]; exact h.bill.neg
  axial hw := by rw [Stem.bill_flip,h.axial hw,neg_zero]

lemma Offers.flip (h : s.Offers w F) : s.Offers w F.flip where
  setUp := h.setUp.flip
  fare {k} ne := Stem.flip_flip k ▸ (h.fare (Kick.flip_ne.mp ne)).flip

lemma Contract.flip (h : s.Contract F) : s.Contract F.flip :=
  ⟨Offers.flip h.call, fun none => (h.sample none).flip⟩

end Show

/-! ## Superposition -/

variable {G : Kick j.a}

lemma Sample.zero : Sample j 0 :=
  fun _ _ _ _ _ _ _ => by simp only [Pi.zero_apply, mul_zero]; exact .const _

lemma Sample.add (h : Sample j F) (g : Sample j G) : Sample j (F+G) := by
  intro k u q i hy hk hv
  simp only [Pi.add_apply, mul_add]
  exact (h _ _ _ _ hy hk hv).add (g _ _ _ _ hy hk hv)

lemma Sample.smul (z : KC) (h : Sample j F) : Sample j (z • F) := by
  intro k u q i hy hk hv
  exact ((Slow.const z).mul (h k u q i hy hk hv)).congr fun _ _ => mul_left_comm ..

namespace Show

lemma Offers.zero : s.Offers w 0 :=
  ⟨.zero, fun ne => (ne rfl).elim⟩

lemma Offers.add (h : s.Offers w F) (g : s.Offers w G) : s.Offers w (F+G) where
  setUp := h.setUp.add g.setUp
  fare {k} ne := by
    by_cases e : F k = 0
    · rw [Pi.add_apply, e, zero_add] at ne
      exact g.fare ne
    · exact h.fare e

lemma Offers.smul (z : KC) (h : s.Offers w F) : s.Offers w (z • F) where
  setUp := h.setUp.smul z
  fare ne := h.fare fun e => ne (by rw [Pi.smul_apply, e, smul_zero])

lemma Contract.zero : s.Contract 0 := ⟨Offers.zero, fun _ => .zero⟩

lemma Contract.add (h : s.Contract F) (g : s.Contract G) : s.Contract (F+G) :=
  ⟨Offers.add h.call g.call, fun n => (h.sample n).add (g.sample n)⟩

lemma Contract.smul (z : KC) (h : s.Contract F) : s.Contract (z • F) :=
  ⟨Offers.smul z h.call, fun n => (h.sample n).smul z⟩

lemma Contract.pair (h : s.Contract F) : s.Contract (F+F.flip) :=
  h.add h.flip

end Show

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora
