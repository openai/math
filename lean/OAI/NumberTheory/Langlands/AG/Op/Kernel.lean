module

public import OAI.NumberTheory.Langlands.AG.Op.Gap

/-!
# The defect kernel

An operation-level counterpart of the derived kernel mechanism of Paper 4 §86.
We obtain universal defects by convolution with one kernel,
the discrepancy of the identity vs. the "pull-push".
-/

@[expose] public section

noncomputable section
open CategoryTheory Limits
namespace OAI.NumberTheory.Langlands.AG.Op

variable {S : Type 1} [Category.{1} S] [BM S] [Biv S] [HasPullbacks S]
  {X P E : S} {f : P ⟶ X} {j : E ⟶ P}

/-- Lifted defect kernel. On `P ×[X] P`, write the diagonal as the pull of `μ`
plus a correction given via `J` by some operation `η` on `P ×[X] E`.
We view `E` on the right (output factor); if also `E` is the preimage
of a center under `f`, the left projection of `P ×[X] E` likewise lands in `E`. -/
def HasDefectKernel (μ : Op f) (J : Op j) : Prop :=
  ∃ (D : S) (p q : D ⟶ P) (s : IsPullback p q f f)
    (d : P ⟶ D) (_ : d ≫ p = 𝟙 _) (dq : d ≫ q = 𝟙 _)
    (H : S) (h : H ⟶ D) (e : H ⟶ E) (t : IsPullback h e q j)
    (η : Op e), η.HasDegree (-1) ∧
      (unit P).post d dq = μ.base s + J.cutPush t η

namespace DefectKernel

section Calculus

variable {ZX ZP : S} {z : ZX ⟶ X} {w : ZP ⟶ P} {fz : ZP ⟶ ZX}

lemma post_post_as {Y Z : S} {i : Z ⟶ Y} {j : Y ⟶ P} {k : Z ⟶ P}
    {g : Y ⟶ X} {h : Z ⟶ X}
    (A : Op h) (pi : BProper i) (pj : BProper j) (rf : BRep f)
    {ei : i ≫ g = h} {ej : j ≫ f = g}
    (eij : i ≫ j = k) (ek : k ≫ f = h) :
    (A.post i ei).post j ej = A.post k ek := by
  subst k
  exact post_post _ pi pj rf ..

lemma cut_add (A B : Op f) (s : IsPullback fz w z f) (x : Op w) :
    (A + B).cutPush s x = A.cutPush s x + B.cutPush s x := by
  simp only [cutPush, thenOp, ← postₗ_apply, ← thenAsₗ_apply, map_add, LinearMap.add_apply]

lemma diag (μ : Op f) (pf : BProper f)
    {D : S} {p q : D ⟶ P} (s : IsPullback p q f f)
    {d : P ⟶ D} (pd : BProper d) (dp : d ≫ p = 𝟙 _) (dq : d ≫ q = 𝟙 _) :
    μ.cutPush s ((unit P).post d dq) = μ := by
  have e : d ≫ q ≫ f = f := by rw [← Category.assoc, dq, Category.id_comp]
  rw [cutPush, thenOp, thenAs_post _ _ pf.rep pd (pf.rep.base s) _ _ (Category.id_comp _) e,
    thenAs_unit _ pf.rep,
    post_post_as _ pd (pf.base s.flip) pf.rep dp (Category.id_comp _), post_id _ pf.rep]

lemma cut_unit (rz : BRep z) (x : Op z) :
    (unit X).cutPush (.id_horiz z) x = x := by
  simpa [post_id _ (.id _), ← A.one_def, capIn_one rz] using
    cutPush_of_base rz (.id _) (unit X) (.id_horiz z) x

lemma cut_succ {ZE : S} {jz : ZE ⟶ ZP} {v : ZE ⟶ E}
    (pf : BProper f) (pj : BProper j) (rz : BRep z)
    (s : IsPullback fz w z f) (t : IsPullback jz v w j)
    (A : Op f) (B : Op j) (x : Op v) :
    (A.thenOp B).cutPush (t.paste_horiz s) x = A.cutPush s (B.cutPush t x) :=
  (sweep_cutPush A B x pf.rep rz (rz.base s) pj (pf.base s.flip) rfl t s.w rfl
    (t.paste_horiz s).w).symm

lemma cut_post {ZE : S} {jz : ZE ⟶ ZP} {v : ZE ⟶ E}
    (pf : BProper f) (pj : BProper j) (rz : BRep z)
    (s : IsPullback fz w z f) (t : IsPullback jz v w j)
    {g : E ⟶ X} {gz : ZE ⟶ ZX} (u : IsPullback gz v z g)
    (e : j ≫ f = g) (ez : jz ≫ fz = gz) (A : Op g) (x : Op w) :
    (A.post j e).cutPush s x = A.cutPush u (x.base t) := by
  subst g gz
  have e : jz ≫ w ≫ f = v ≫ j ≫ f := by rw [← Category.assoc, t.w, Category.assoc]
  rw [cutPush, thenOp, post_thenAs _ _ pj pf.rep (rz.base s) t _ _ rfl e,
    post_post _ (pj.base t.flip) (pf.base s.flip) rz _ _ u.w]
  rfl

lemma cut_base {X' P' ZX' ZP' : S}
    {x : X' ⟶ X} {p : P' ⟶ P} {xZ : ZX' ⟶ ZX} {pZ : ZP' ⟶ ZP}
    {z' : ZX' ⟶ X'} {w' : ZP' ⟶ P'} {f' : P' ⟶ X'} {fz' : ZP' ⟶ ZX'}
    (pf : BProper f) (rz : BRep z)
    (s : IsPullback fz w z f) (s' : IsPullback fz' w' z' f')
    (sf : IsPullback p f' f x) (sz : IsPullback xZ z' z x) (sw : IsPullback pZ w' w p)
    (eq : pZ ≫ fz = fz' ≫ xZ)
    (A : Op f) (b : Op w) :
    (A.cutPush s b).base sz = (A.base sf).cutPush s' (b.base sw) := by
  have u : IsPullback pZ fz' fz xZ :=
    .of_bot (by rw [s.w, s'.w]; exact sw.paste_vert sf) eq sz
  rw [cutPush, post_base _ (pf.base s.flip) rz sz u s'.w (sw.paste_vert sf),
    thenOp, thenAs_base _ _ pf.rep (rz.base s) sf sw rfl]
  rfl

end Calculus

section Geometry

/-! Both base change and convolution use the same cartesian cube. -/

variable {X' P' : S} {x : X' ⟶ X} {p : P' ⟶ P} {f' : P' ⟶ X'}

omit [BM S] [Biv S] [HasPullbacks S] in
lemma cube {Y D Y' D' : S} {g : Y ⟶ X} {a : D ⟶ P} {b : D ⟶ Y}
    {g' : Y' ⟶ X'} {a' : D' ⟶ P'} {b' : D' ⟶ Y'} {y : Y' ⟶ Y}
    (s : IsPullback a b f g) (s' : IsPullback a' b' f' g')
    (sf : IsPullback p f' f x) (sg : IsPullback y g' g x) :
    ∃ v : D' ⟶ D, IsPullback v a' a p ∧ IsPullback v b' b y := by
  have whole : IsPullback (a' ≫ p) b' f (y ≫ g) := by
    rw [sg.w]
    exact s'.paste_horiz sf
  obtain ⟨v, sb, w⟩ := map_pb whole s rfl
  have sa : IsPullback v a' a p :=
    .of_right (by rw [sb.w, sf.w]; exact s'.flip.paste_horiz sg) w s.flip
  exact ⟨v, sa, sb⟩

omit [BM S] [Biv S] [HasPullbacks S] in
lemma diagonal {D D' : S} {a b : D ⟶ P} {a' b' : D' ⟶ P'} {v : D' ⟶ D}
    (s : IsPullback a b f f) (s' : IsPullback a' b' f' f')
    (sa : IsPullback v a' a p) (sb : IsPullback v b' b p)
    {d : P ⟶ D} (da : d ≫ a = 𝟙 _) (db : d ≫ b = 𝟙 _) :
    ∃ d' : P' ⟶ D', d' ≫ a' = 𝟙 _ ∧ d' ≫ b' = 𝟙 _ ∧ IsPullback p d' d v := by
  obtain ⟨d', da', db'⟩ := s'.exists_lift (𝟙 _) (𝟙 _) rfl
  refine ⟨d', da', db', .of_bot (by rw [da', da]; exact .id_vert p) ?_ sa⟩
  apply s.hom_ext
  · rw [Category.assoc, da, Category.assoc, sa.w, ← Category.assoc d', da']
    simp
  · rw [Category.assoc, db, Category.assoc, sb.w, ← Category.assoc d', db']
    simp

end Geometry

end DefectKernel

open DefectKernel

variable [ProperCancel S] {μ : Op f} {J : Op j}

lemma HasDefectKernel.base (k : μ.HasDefectKernel J) (pf : BProper f) (pj : BProper j)
    {X' P' E' : S} {x : X' ⟶ X} {y : P' ⟶ P} {z : E' ⟶ E}
    {f' : P' ⟶ X'} {j' : E' ⟶ P'}
    (sf : IsPullback y f' f x) (sj : IsPullback z j' j y) :
    (μ.base sf).HasDefectKernel (J.base sj) := by
  obtain ⟨D, p, q, s, d, dp, dq, H, h, e, t, η, dη, eq⟩ := k
  obtain ⟨D', p', q', s'⟩ := obtain_pb f' f'
  obtain ⟨H', h', e', t'⟩ := obtain_pb q' j'
  obtain ⟨v, sp, sq⟩ := cube s s' sf sf
  obtain ⟨w, sh, se⟩ := cube t t' sq sj
  obtain ⟨d', dp', dq', sd⟩ := diagonal s s' sp sq dp dq
  have rq := pf.rep.base s
  have pd : BProper d := .of_comp (by rw [dq]; exact .id _) rq
  refine ⟨D', p', q', s', d', dp', dq', H', h', e', t', _, dη.base se, ?_⟩
  apply_fun baseₗ sq at eq
  rw [map_add, baseₗ_apply, post_base _ pd rq sq sd dq' (.id_vert y), unit_base,
    baseₗ_apply, baseₗ_apply, cut_base pj rq t t' sj sq se sh.w] at eq
  rw [eq, base_base, base_base]
  simp only [sp.w, sf.w]

/-- Convolution with the kernel. The action takes as input a supported
operation pulled to `P ×[X] E` along projection from the input side,
then integrates to give an operation on `E` (both supports lying over
the given one on `X`). If `E` comes from a center on `X`, that input therefore
even passes through restriction to `E`. -/
lemma HasDefectKernel.convolution (k : μ.HasDefectKernel J) (pf : BProper f) (pj : BProper j) :
    ∃ (H : S) (r : H ⟶ P) (e : H ⟶ E), IsPullback r e f (j ≫ f) ∧
    ∃ η : Op e, η.HasDegree (-1) ∧
    ∀ ⦃X' P' E' : S⦄ ⦃x : X' ⟶ X⦄ ⦃y : P' ⟶ P⦄ ⦃z : E' ⟶ E⦄
      ⦃f' : P' ⟶ X'⦄ ⦃j' : E' ⟶ P'⦄, BRep x →
      ∀ (sf : IsPullback f' y x f) (sj : IsPullback j' z y j),
      ∃ (H' : S) (w : H' ⟶ H) (r' : H' ⟶ P') (e' : H' ⟶ E')
        (_ : IsPullback r' e' f' (j' ≫ f'))
        (sr : IsPullback r' w y r) (se : IsPullback e' w z e),
        ∀ a : Op y, a = (μ.cutPush sf a).base sf +
          J.cutPush sj (η.cutPush se (a.base sr)) := by
  obtain ⟨D, p, q, s, d, dp, dq, H, h, e, t, η, dη, eq⟩ := k
  refine ⟨H, _, e, t.paste_horiz s, η, dη, ?_⟩
  intro X' P' E' x y z f' j' rx sf sj
  obtain ⟨D', p', q', s'⟩ := obtain_pb f' f'
  obtain ⟨H', h', e', t'⟩ := obtain_pb q' j'
  obtain ⟨v, sp, sq⟩ := cube s s' sf.flip sf.flip
  obtain ⟨w, sh, se⟩ := cube t t' sq sj.flip
  obtain ⟨d', dp', dq', sd⟩ := diagonal s s' sp sq dp dq
  have pq := pf.base s
  have pd : BProper d := .of_comp (by rw [dq]; exact .id _) pq.rep
  have ry := rx.base sf
  refine ⟨H', w, _, _, t'.paste_horiz s', sh.flip.paste_horiz sp.flip, se.flip, fun a => ?_⟩
  rw [← base_base a sp.flip sh.flip]
  have id : ((unit P).post d dq).cutPush sq.flip (a.base sp.flip) = a := by
    rw [cut_post pq pd ry sq.flip sd.flip (.id_horiz y) dq dq', cut_unit ry,
      base_base_as _ _ _ (.id_horiz y) dp dp', base_id]
  have corr := cut_post pq (pj.base t.flip) ry sq.flip sh.flip
    (se.flip.paste_horiz sj) t.w t'.w (J.thenOp η) (a.base sp.flip)
  rw [cut_succ pj (pq.base t) ry sj se.flip] at corr
  rw [cut_base pf rx sf sq.flip s sf sp.flip s'.w, ← corr]
  rw [eq, cut_add] at id
  exact id.symm

lemma HasDefectKernel.gap (k : μ.HasDefectKernel J) (pf : BProper f) (pj : BProper j) :
    μ.Gap J := by
  obtain ⟨_, _, _, _, η, dη, conv⟩ := k.convolution pf pj
  intro X' P' E' x y z f' j' rx sf sj a i da
  obtain ⟨_, _, _, _, _, _, _, eq⟩ := conv rx sf sj
  refine ⟨_, ?_, eq a⟩
  rw [show i - 1 = -1 + i by omega]
  exact dη.cutPush (da.base _) _

lemma HasDefectKernel.ugap (k : μ.HasDefectKernel J) (pf : BProper f) (pj : BProper j) :
    μ.UGap J := by
  intro _ _ _ _ _ _ _ _ sf sj
  exact (k.base pf pj sf sj).gap (pf.base sf) (pj.base sj)

variable {C : S} {i : C ⟶ X} {q : E ⟶ C}

omit [ProperCancel S] in
/-- Apply blowup glue/defect on the diagonal, producing a map-transfer
operation together with its defect kernel. -/
lemma lift_kernel (pf : BProper f) (pj : BProper j)
    (sq : IsPullback j q f i) (glue : OpGlueSquare j q f i)
    (mj : IsPullback (𝟙 E) (𝟙 E) j j)
    (dJ : J.HasDegree 1) {ξ : A E} (dξ : Op.HasDegree ξ 1) (selfJ : J.base mj = -ξ)
    {Q : Op q} {m : ℕ} (pos : 0 < m) (strong : Q.Strong (1-m)) (proj : Q.ProjLaw ξ m) :
    ∃ ν : Op f, ν.HasDegree 0 ∧ ν.HasDefectKernel J := by
  obtain ⟨D, a, b, s⟩ := obtain_pb f f
  obtain ⟨d, da, db⟩ := s.exists_lift (𝟙 _) (𝟙 _) rfl
  obtain ⟨H, h, e, t⟩ := obtain_pb b j
  obtain ⟨l, u, w⟩ := map_pb (t.paste_horiz s) sq sq.w.symm
  have deg := (unit_degree _).post db
  obtain ⟨ν, η, dν, dη, eq, _⟩ := blowup_defect (by simpa) mj pf.rep pj
    t (.id_horiz e) u s sq (by rw [Category.id_comp, w]) pos strong proj dξ dJ
    (by simpa) deg (deg.base t) (base_id _).symm
  rw [base_id] at eq
  exact ⟨ν, dν, D, a, b, s, d, da, db, H, h, e, t, η, dη, eq⟩

/-- Using glue on the diagonal kernel yields the universal defect
calculation, even for arbitrary base change that we have not prepared. -/
lemma ugap_of_glue (pf : BProper f) (pj : BProper j)
    (sq : IsPullback j q f i) (glue : OpGlueSquare j q f i)
    (mj : IsPullback (𝟙 E) (𝟙 E) j j)
    (norm : μ.post f (Category.comp_id f) = (1 : A X)) (ann : μ.thenAs J rfl = 0)
    (dJ : J.HasDegree 1) {ξ : A E} (dξ : Op.HasDegree ξ 1) (selfJ : J.base mj = -ξ)
    {Q : Op q} {m : ℕ} (pos : 0 < m) (strong : Q.Strong (1-m))
    (proj : Q.ProjLaw ξ m) : UGap μ J := by
  obtain ⟨ν, _, k⟩ := lift_kernel pf pj sq glue mj dJ dξ selfJ pos strong proj
  have h : μ = ν := by
    obtain ⟨_, _, _, s, d, da, db, _, _, _, t, η, _, eq⟩ := k
    have pd : BProper d := .of_comp (by rw [db]; exact .id _) (pf.rep.base s)
    have cut := diag μ pf s pd da db
    rw [eq, cutPush_base_add pf.rep pf pj s t norm ann] at cut
    exact cut.symm
  rw [h]
  exact k.ugap pf pj

/-- Center descent by the same kernel calculation: pushing gives
exact pullbacks (also on the center, by detection). -/
lemma HasDefectKernel.center (k : μ.HasDefectKernel J)
    (sq : IsPullback j q f i) (ri : BRep i) (pf : BProper f) (pj : BProper j)
    (neg : ∀ a : A E, a.HasDegree (-1) → a = 0)
    (inj : Function.Injective (A.pull q))
    (mj : IsPullback (𝟙 E) (𝟙 E) j j) (mi : IsPullback (𝟙 C) (𝟙 C) i i)
    {a : Op j} {b : A C} (agree : a.base mj = A.pull q b) :
    let I := μ.cutPush sq.flip a
    I.base sq.flip = a ∧ I.base mi = b := by
  intro I
  suffices u : I.base sq.flip = a by
    refine ⟨u, inj ?_⟩
    rw [← agree, ← u, A.pull_apply, base_base, base_base]
    simp [sq.w]
  obtain ⟨H, r, e, cart, η, dη, conv⟩ := k.convolution pf pj
  obtain ⟨H', w, r', e', cart', sr, se, eq⟩ := conv ri sq.flip mj
  obtain ⟨l, pb, lj⟩ := map_pb cart sq sq.w.symm
  have compare : a.base sr = (a.base mj).base se := by
    obtain ⟨v, sv, ev⟩ := map_pb sr mj lj
    rw [← base_base_as a mj sv sr lj ev, agree,
      A.pull_apply, base_base, base_base]
    simp only [Category.comp_id] at ev
    simp only [ev, pb.w, cart'.w, Category.id_comp]
  specialize eq a
  rw [compare, cutPush_of_base (.id _) (pf.base cart),
    neg _ (dη.post _)] at eq
  rw [capIn, map_zero, LinearMap.zero_apply] at eq
  change a = I.base _ + J.sweep _ _ 0 at eq
  rw [map_zero, add_zero] at eq
  exact eq.symm

variable {Q : Op q} {ξ : A E} {c : ℕ → A C} {m : ℕ}

/-- Kernel proof of `excess` using transfer as well as glue. -/
lemma NormalBundle.kernel_excess (h : Q.NormalBundle ξ c m)
    (sq : IsPullback j q f i) (glue : OpGlueSquare j q f i) (ri : BRep i)
    (mj : IsPullback (𝟙 E) (𝟙 E) j j) (mi : IsPullback (𝟙 C) (𝟙 C) i i)
    {J : Op j} (dj : J.HasDegree 1) (norm : J.base mj = -ξ)
    (pos : 0 < m) (strong : Q.Strong (1-m)) (pf : BProper f) (pj : BProper j)
    (neg : ∀ a : A E, a.HasDegree (-1) → a = 0) :
    ∃ I : Op i, I.HasDegree m ∧ I.base sq.flip = capOut (A.excess q ξ c m) j J ∧
      I.base mi = c m := by
  obtain ⟨μ, dμ, k⟩ := lift_kernel pf pj sq glue mj dj h.degree norm pos strong h.proj
  have inj : Function.Injective (A.pull q) := by
    cases m
    · omega
    · exact h.proj.pull_injective
  refine ⟨_, ?_, k.center sq ri pf pj neg inj mj mi ?_⟩
  · convert dμ.cutPush (dj.capOut h.excess_degree) sq.flip using 1
    omega
  · rw [capOut_self _ _ pj.rep, norm, h.self]

end OAI.NumberTheory.Langlands.AG.Op
