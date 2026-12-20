module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Stages
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.API
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Transport
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Returning the two compactness problems
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split.Round
open Sheet MeasureTheory Coh OAI.NumberTheory.HeckeWeil.AR

variable {W V : Coh}

@[expose] public def Desc (P A : W.C.Ob) (x : W.G.Cut) (ℓ c : ℝ) : Prop :=
  ∃ B y, Spectator B ∧ W.Clear (P*B) y ∧ len y = ℓ ∧ cost P A x B y = c

variable [W.Core] [V.Core] (F : Strong W V)

private lemma spec {B : W.C.Ob} : Spectator (F.c.ob B) ↔ Spectator B :=
  ⟨fun h ↦ ⟨F.neutral_iff.mp h.neutral, (F.r B).symm.trans h.rank⟩,
   fun h ↦ ⟨F.neutral h.neutral, (F.r B).trans h.rank⟩⟩

variable {P A : W.C.Ob} {x : W.G.Cut}

private lemma clear (hx : W.Clear (P*A) x) :
    V.Clear (F.c.ob P * F.c.ob A) (F.g.cut x) := by
  rw [← F.c.ob_mulT]; exact F.clear hx

private lemma cost_eq {B : W.C.Ob} {y : W.G.Cut}
    (hx : W.Clear (P*A) x) (hy : W.Clear (P*B) y) :
    cost (F.c.ob P) (F.c.ob A) (F.g.cut x) (F.c.ob B) (F.g.cut y) = cost P A x B y := by
  have := hx.split_le_mul
  have := hy.split_le_mul
  unfold cost gcyl
  rwₒ [← F.g.dist_cut (X := gen P * gen A * gen B) (U := x * _) _]
  unfold cyl gen
  rwₒ [F.g.cut_mul, F.g.cut_fullT, F.g.cut_mapT, F.g.cut_mul, F.g.cut_fullT, F.g.arr_mulT,
    F.g.arr_swapT, F.g.arr_idT, F.eta_ob, F.eta_ob, F.eta_ob]

variable {ℓ c : ℝ}

private lemma Desc.push (hx : W.Clear (P*A) x) (h : Desc P A x ℓ c) :
    Desc (F.c.ob P) (F.c.ob A) (F.g.cut x) ℓ c := by
  obtain ⟨B, y, b, hy, rfl, rfl⟩ := h
  exact ⟨_, _, (spec F).mpr b, clear F hy, F.len_cut hy.le, cost_eq F hx hy⟩

private lemma Desc.lift [W.Dense] [W.Trimmed] [F.Trim] (hx : W.Clear (P*A) x)
    (h : Desc (F.c.ob P) (F.c.ob A) (F.g.cut x) ℓ c) : Desc P A x ℓ c := by
  obtain ⟨B', y', b, hy, rfl, rfl⟩ := h
  obtain ⟨B, rfl⟩ := Strong.Trim.surj (F := F) B'
  rw [← F.c.ob_mulT] at hy
  obtain ⟨y, r, rfl⟩ := F.liftReg hy.reg
  have k : W.Clear (P*B) y := ⟨r, F.neutral_of hy.neutral, (F.deg r).symm.trans hy.eq⟩
  exact ⟨_, _, (spec F).mp b, k, (F.len_cut r.le).symm, (cost_eq F hx k).symm⟩

public lemma desc (ret : Returns F) (hx : W.Clear (P*A) x)
    (h : Desc (F.c.ob P) (F.c.ob A) (F.g.cut x) ℓ c) : Desc P A x ℓ c := by
  obtain ⟨T, _, _, _, r, a, b, c⟩ := ret
    ((W.near_c_ob P).and ((W.near_c_ob A).and (W.near_g_cut x)))
  have k := clear r.up hx
  rw [← r.out.c_ob, ← r.out.c_ob, ← r.out.g_cut] at h
  simpa only [r.roundtrip_eq.c_ob, r.roundtrip_eq.g_cut, a, b, c] using
    (h.lift r.via k).push r.back k

/-! ## Duels -/

variable {G : Type} [MeasurableSpace G]

section

variable {X : W.G.Ob} {Y : V.G.Ob}

private lemma pushLabel (e : F.g.ob X = Y) {L : Label X.End G} (h : L.IntegralOn A) :
    ∃ L' : Label Y.End G, L'.IntegralOn (F.c.ob A) ∧ ∀ s, F.g.arr (L.proj s) = L'.proj s := by
  subst Y
  have t := (F.g.isometry_mapEnd (F.g.dom_all X)).continuous
  refine ⟨L.post _, ⟨fun s ↦ ?_⟩, fun s ↦ congrArg Ob.Hom.arr (L.event_post t s).symm⟩
  rw [Label.proj, L.event_post t s]
  exact F.integral (h.proj s)

private lemma liftLabel [W.Dense] [W.Trimmed] [F.Trim]
    (a : gen A = X) (e : F.g.ob X = Y) {L' : Label Y.End G} (h : L'.IntegralOn (F.c.ob A)) :
    ∃ L : Label X.End G, L.IntegralOn A ∧ ∀ s, F.g.arr (L.proj s) = L'.proj s := by
  subst Y X
  choose f i p using fun s ↦ F.trim_liftIntegral (h.proj s)
  have t := F.g.isometry_mapEnd (F.g.dom_all (gen A))
  obtain ⟨L, rfl⟩ := L'.exists_post t fun s ↦ ⟨⟨_, (i s).on⟩, Ob.Hom.ext (p s)⟩
  have r (s) := congrArg Ob.Hom.arr (L.event_post t.continuous s).symm
  refine ⟨L, ⟨fun s ↦ ?_⟩, r⟩
  rw [(F.g.arr_injT ((L.on_proj s).par (i s).on)).mp ((r s).trans (p s).symm)]
  exact i s

end

section

variable {B C : W.C.Ob} {A' B' C' : V.C.Ob}
  {L : Label (gen A * gen B).End G} {L' : Label (gen A' * gen B').End G}

public structure Edge
    (L : Label (gen A * gen B).End G) (L' : Label (gen A' * gen B').End G) : Prop where
  left : F.c.ob A = A'
  right : F.c.ob B = B'
  proj (s) : F.g.arr (L.proj s) = L'.proj s

private lemma gen_pair (a : F.c.ob A = A') (b : F.c.ob B = B') :
    F.g.ob (gen A * gen B) = gen A' * gen B' := by
  unfold gen
  rw [F.g.ob_mulT, ← F.eta_ob, ← F.eta_ob, a, b]

private lemma push (a : F.c.ob A = A') (b : F.c.ob B = B') (h : L.IntegralOn (A*B)) :
    ∃ L' : Label (gen A' * gen B').End G, L'.IntegralOn (A'*B') ∧ Edge F L L' := by
  obtain ⟨L', i, p⟩ := pushLabel F (gen_pair F a b) h
  rw [F.c.ob_mulT, a, b] at i
  exact ⟨L', i, a, b, p⟩

private lemma liftEdge [W.Dense] [W.Trimmed] [F.Trim]
    (a : F.c.ob A = A') (b : F.c.ob B = B') (h : L'.IntegralOn (A'*B')) :
    ∃ L : Label (gen A * gen B).End G, L.IntegralOn (A*B) ∧ Edge F L L' := by
  have i : L'.IntegralOn (F.c.ob (A*B)) := by rwa [F.c.ob_mulT, a, b]
  obtain ⟨L, j, p⟩ := liftLabel F (gen_mul A B) (gen_pair F a b) i
  exact ⟨L, j, a, b, p⟩

private lemma tgt (a : F.c.ob A = A') : (F.g.link (gen A)).tgt = gen A' :=
  (F.g.tgt_link (by wt)).trans ((F.eta_ob A).symm.trans (congrArg gen a))

variable {F}

private lemma Edge.maps (e : Edge F L L') :
    (F.g.link (gen A) * F.g.link (gen B)).MapsLabel L L' := by
  rw [← F.g.link_mulT]
  have d := F.g.dom_all (gen A * gen B)
  exact ⟨F.g.src_link d, (F.g.tgt_link d).trans (gen_pair F e.left e.right),
    fun s ↦ (F.g.link_arr (L.on_proj s) d d).trans (e.proj s)⟩

private lemma Edge.tri [Group G] [MeasurableMul₂ G] [StandardBorelSpace G]
    {M : Label (gen B * gen C).End G} {M' : Label (gen B' * gen C').End G}
    {N : Label (gen A * gen C).End G} {N' : Label (gen A' * gen C').End G}
    (e : Edge F L L') (m : Edge F M M') (n : Edge F N N') :
    L'.Triangle M' N' ↔ L.Triangle M N :=
  e.maps.triangle_iff m.maps n.maps (F.g.src_link (by wt)) (tgt F e.left)
    (F.g.src_link (by wt)) (tgt F e.right) (F.g.src_link (by wt)) (tgt F m.right)

end

variable [Group G]

@[expose] public def Success (o : Root W G) (μ : ProbabilityMeasure G) : Prop :=
  ∃ d : Duel o, d.Valid ∧ W.slope d.l.B = 1 ∧ W.slope d.r.B = 1 ∧ o.game.prob d = μ

variable {o : Root W G} {p : Root V G}

private lemma prob_eq {F : Strong W V} {d : Duel o} {d' : Duel p} (e : Edge F d.V d'.V) :
    p.game.prob d' = o.game.prob d :=
  congrArg FiniteMeasure.normalize (Subtype.ext e.maps.law)

variable [MeasurableMul₂ G] [StandardBorelSpace G]

private lemma pushRoot (h : o.Valid) : ∃ p : Root V G, p.Valid ∧ Edge F o.Z p.Z := by
  obtain ⟨Z, i, e⟩ := push F rfl rfl h.integral
  exact ⟨⟨_, Z⟩, ⟨F.neutral h.neutral, (F.r _).symm ▸ h.pos, i,
    (e.tri e e).mpr h.cocycle⟩, e⟩

variable {F} {μ : ProbabilityMeasure G}

private lemma pushShore (e : Edge F o.Z p.Z) (hp : p.Valid)
    {s : Shore o} (h : s.Valid) (u : W.slope s.B = 1) :
    ∃ t : Shore p, t.Valid ∧ V.slope t.B = 1 ∧ Edge F s.U t.U := by
  obtain ⟨U, i, a⟩ := push F e.left rfl h.integral
  exact ⟨⟨_, U⟩, ⟨hp, F.bundle h.bundle, i, (e.tri a a).mpr h.triangle⟩,
    (F.slope h.bundle).trans u, a⟩

private lemma pushSuccess (e : Edge F o.Z p.Z) (hp : p.Valid) (h : Success o μ) :
    Success p μ := by
  obtain ⟨d, h, l, r, rfl⟩ := h
  obtain ⟨s, a, l', g⟩ := pushShore e hp h.left l
  obtain ⟨t, b, r', k⟩ := pushShore e hp h.right r
  obtain ⟨Z, i, f⟩ := push F g.right k.right h.integral
  exact ⟨⟨s, t, Z⟩, ⟨a, b, i, (g.tri f k).mpr h.triangle⟩, l', r', prob_eq f⟩

section

variable [W.Dense] [W.Trimmed] [F.Trim]

private lemma liftShore (e : Edge F o.Z p.Z) (ho : o.Valid)
    {t : Shore p} (h : t.Valid) (u : V.slope t.B = 1) :
    ∃ s : Shore o, s.Valid ∧ W.slope s.B = 1 ∧ Edge F s.U t.U := by
  obtain ⟨B, b, r⟩ := F.liftBundle h.bundle
  obtain ⟨U, i, a⟩ := liftEdge F e.left r h.integral
  exact ⟨⟨_, U⟩, ⟨ho, b, i, (e.tri a a).mp h.triangle⟩,
    (F.slope b).symm.trans (r.symm ▸ u), a⟩

private lemma liftSuccess (e : Edge F o.Z p.Z) (ho : o.Valid) (h : Success p μ) :
    Success o μ := by
  obtain ⟨d, h, l, r, rfl⟩ := h
  obtain ⟨s, a, l', g⟩ := liftShore e ho h.left l
  obtain ⟨t, b, r', k⟩ := liftShore e ho h.right r
  obtain ⟨Z, i, f⟩ := liftEdge F g.right k.right h.integral
  exact ⟨⟨s, t, Z⟩, ⟨a, b, i, (g.tri f k).mp h.triangle⟩, l', r', (prob_eq f).symm⟩

end

public lemma duel (ret : Returns F) (ho : o.Valid) :
    ∃ p : Root V G, p.Valid ∧ Edge F o.Z p.Z ∧ ∀ μ, Success p μ → Success o μ := by
  obtain ⟨T, _, _, _, r, a, b⟩ := ret
    ((W.near_c_ob o.A).and (W.near_forall (fun s ↦ W.near_g_arr (o.Z.proj s))))
  obtain ⟨q, hq, e⟩ := pushRoot r.up ho
  obtain ⟨p, hp, g⟩ := pushRoot r.via hq
  have m : F.c.ob o.A = p.A := by rw [← r.out.c_ob, e.left, g.left]
  have n : r.back.c.ob q.A = o.A := by rw [← e.left, r.roundtrip_eq.c_ob, a]
  have k : Edge r.back q.Z o.Z := ⟨n, n, fun s ↦ by rw [← e.proj, r.roundtrip_eq.g_arr, b]⟩
  exact ⟨p, hp, ⟨m, m, fun s ↦ by rw [← r.out.g_arr, e.proj, g.proj]⟩,
    fun _ h ↦ pushSuccess k ho (liftSuccess g hq h)⟩

end OAI.NumberTheory.BSD.RADCOM.Split.Round
