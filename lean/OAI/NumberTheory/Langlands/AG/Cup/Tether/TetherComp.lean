module

public import OAI.NumberTheory.Langlands.AG.Tether

/-!
# Composition of cycle transforms

Given transforms for maps p, q, one wants a transform for map qp with
factorization law: on a test square for qp split into test squares
for p and q, the cycle transform is the composite.

To stay in top degrees, it suffices to assume that p takes charted
tests to charted tests with a dimension bound. Then we can prove the
factorization law, since the two middle spaces (chosen and given) are
canonically isomorphic, using pushforward functoriality.

We also obtain validity of the composite.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace Cup.Tether

open Space

variable {k : Type} [Field k]
variable {O O' O'' X X' X'' Y Y'' : Space k}
variable {p : O' ⟶ O} {q : O'' ⟶ O'} {f : X ⟶ O} {f' : X' ⟶ O'} {f'' : X'' ⟶ O''}
variable {u : X'' ⟶ X} {v : Y'' ⟶ Y} {j : Y ⟶ X} {j'' : Y'' ⟶ X''}

/-- Middle test. -/
structure Step (s : IsPullback f'' u (q ≫ p) f) where
  Z : Space k
  g : Z ⟶ O'
  lo : Z ⟶ X
  hi : X'' ⟶ Z
  eq : hi ≫ lo = u
  bot : IsPullback g lo p f
  top : IsPullback f'' hi q g

def step (s : IsPullback f'' u (q ≫ p) f) : Step s where
  Z := pb p f
  g := pb.fst ..
  lo := pb.snd ..
  hi := (pb.isPullback p f).lift (f'' ≫ q) u (by rw [Category.assoc,s.w])
  eq := (pb.isPullback p f).lift_snd ..
  bot := pb.isPullback ..
  top := IsPullback.of_bot (by rw [IsPullback.lift_snd]; exact s)
    ((pb.isPullback p f).lift_fst ..).symm (pb.isPullback ..)

variable {s : IsPullback f'' u (q ≫ p) f}

/-- Factor comparison of test squares. -/
lemma cross (sx : Step s) (t : IsPullback j'' v u j) (sy : Step (t.paste_horiz s)) :
    ∃ i : sy.Z ⟶ sx.Z, i ≫ sx.g = sy.g ∧ IsPullback i sy.lo sx.lo j ∧
      IsPullback j'' sy.hi sx.hi i := by
  obtain ⟨i,e,a⟩ : ∃ i, i ≫ sx.g = sy.g ∧ IsPullback i sy.lo sx.lo j := by
    refine ⟨sx.bot.lift sy.g (sy.lo ≫ j) (by rw [Category.assoc,sy.bot.w]),
      sx.bot.lift_fst .., .of_right (by rw [IsPullback.lift_fst]; exact sy.bot)
        (sx.bot.lift_snd ..) sx.bot⟩
  refine ⟨i,e,a,.of_bot (by rw [sx.eq,sy.eq]; exact t) ?_ a⟩
  apply sx.bot.hom_ext
  · rw [Category.assoc,Category.assoc,e,← sx.top.w,← sy.top.w,Category.assoc]
  · rw [Category.assoc,Category.assoc,sx.eq,t.w,a.w,← Category.assoc,sy.eq]

/-- Dimension condition on tests required to compose. -/
structure Room (p : O' ⟶ O) (d : ℤ) : Prop where
  charted {X X' : Space k} {f : X ⟶ O} {f' : X' ⟶ O'} {a : X' ⟶ X}
    (s : IsPullback f' a p f) (hx : Charted X) : Charted X'
  dim {X X' : Space k} {f : X ⟶ O} {f' : X' ⟶ O'} {a : X' ⟶ X} {n : ℤ}
    (s : IsPullback f' a p f) (hx : Charted X)
    (hd : DimLE X n) : DimLE X' (n - d)

variable [BM (Space k)] [ChartChow k]

def along (α : Tether p) (β : Tether q) (d : ℤ) (sx : Step s) : Transform X X'' :=
  fun n n'' => β.app sx.top n'' ∘ₗ α.app sx.bot (n - d)

/-- Composition, using degree of the first transform. -/
def comp (α : Tether p) (β : Tether q) (d : ℤ) : Tether (q ≫ p) where
  app s := along α β d (step s)

variable {α : Tether p} {β : Tether q} {d e : ℤ}
variable [Biv (Space k)] [ChartedAPI k]

lemma rule_along (hα : α.Valid d) (hβ : β.Valid e) (hp : Room p d)
    (sx : Step s)
    {g : Y ⟶ O} {g'' : Y'' ⟶ O''} {s' : IsPullback g'' v (q ≫ p) g}
    (sy : Step s') (t : IsPullback j'' v u j) (w : j ≫ f = g) (w' : j'' ≫ f'' = g'')
    (hx : Charted X) (hx'' : Charted X'') (hy : Charted Y) (hy'' : Charted Y'') :
    Rule t (d + e) (along α β d sx) (along α β d sy) := by
  subst g g''
  obtain ⟨i,hi,r,l⟩ := cross sx t sy
  have h := hα.rule sx.bot r hx (hp.charted sx.bot hx) hy (hp.charted sy.bot hy)
  have h' := hβ.rule sx.top l (hp.charted sx.bot hx) hx'' (hp.charted sy.bot hy) hy''
  rw [α.app_congr (r.paste_horiz sx.bot) sy.bot rfl hi] at h
  rw [β.app_congr (l.paste_horiz sx.top) sy.top hi rfl] at h'
  constructor
  · intro n n' a c b g hn hj z
    rw [along,along,LinearMap.comp_apply,LinearMap.comp_apply,
      h.push a (hp.dim sx.bot hx a) b (hp.dim sy.bot hy b) (by omega) hj,
      h'.push (hp.dim sx.bot hx a) c (hp.dim sy.bot hy b) g (by omega) (hj.base r.flip)]
  · intro n n' a c hn hj z
    rw [along,along,LinearMap.comp_apply,LinearMap.comp_apply,
      h'.pull (hp.dim sx.bot hx a) c (by omega) (ChartedAPI.etale_base hj r.flip),
      h.pull a (hp.dim sx.bot hx a) (by omega) hj]
  · intro n n' m m' a c b g hn hm hj γ hγ z
    have hγ' : (γ.base r.flip).HasDegree ((n - d) - (m - d)) := by
      rw [show (n - d) - (m - d) = n - m by omega]
      exact hγ.base _
    have eq : (γ.base r.flip).base l.flip = γ.base t.flip := by
      rw [Op.base_base]
      simp only [sx.eq, sy.eq]
    rw [along,along,LinearMap.comp_apply,LinearMap.comp_apply, ← eq,
      h'.comm (hp.dim sx.bot hx a) c (hp.dim sy.bot hy b) g (by omega) (by omega)
        (hj.base r.flip) hγ',
      h.comm a (hp.dim sx.bot hx a) b (hp.dim sy.bot hy b) (by omega) (by omega) hj hγ]

lemma Valid.comp (hα : α.Valid d) (hβ : β.Valid e) (hp : Room p d) :
    (α.comp β d).Valid (d + e) where
  rule s t := rule_along hα hβ hp (step s) (step (t.paste_horiz s)) t rfl rfl

/-- Composition formula for application to top cycles. -/
lemma app_comp (hα : α.Valid d) (hβ : β.Valid e) (hp : Room p d)
    (s : IsPullback f'' u (q ≫ p) f)
    {a : X' ⟶ X} {b : X'' ⟶ X'} (r : IsPullback f' a p f)
    (t : IsPullback f'' b q f') (w : b ≫ a = u)
    (hx : Charted X) (hx'' : Charted X'') {n n' n'' : ℤ}
    (hd : DimLE X n) (hd'' : DimLE X'' n'')
    (hn : n - n' = d) (hn' : n' - n'' = e) (z : ECy X n) :
    (α.comp β d).app s n'' z = β.app t n'' (α.app r n' z) := by
  obtain rfl : n' = n - d := by omega
  let sx : Step s := ⟨X',f',a,b,w,r,t⟩
  have h := rule_along hα hβ hp (step s) sx (.id_horiz u)
    (Category.id_comp _) (Category.id_comp _) hx hx'' hx hx''
  have := h.pull hd hd'' (by omega) (ChartedAPI.etale_isIso _) z
  rw [ECy.pull_id,ECy.pull_id] at this
  exact this

end Cup.Tether
end OAI.NumberTheory.Langlands.AG
