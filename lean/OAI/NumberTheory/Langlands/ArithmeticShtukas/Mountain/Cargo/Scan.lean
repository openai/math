module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Motion
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.EngineRun
import OAI.NumberTheory.Langlands.BUP.Matches.UltraRank
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Spire.SpireLimit
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.UltraCut

/-!
# Travel through returns

-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Cargo

open DG CategoryTheory LatticeModifications Cache Sweep Detect.Signal Filter Topology

/-- A narrow-priced bulk object has representative also narrow,
possibly with slightly larger width. -/
private lemma snow [BUP.Law] {I : Type} {U : UFrame I} {cs : I → DGCat.{0}} [∀ i, Stable (cs i)] [U.CI]
    {K : BUP U cs} {P : ∀ i, Price (cs i).triCat}
    (m : K.MatchesNow P) {a b p q : ℝ} (l : a < p) (r : q < b)
    {v} (n : (K.nowPrice P m.priced).Icc p q v) :
    ∃ z, Nonempty (K.ob z ≅ v) ∧ ∀ᶠ i in U.f, (P i).Icc a b (z.val i) := by
  let Q := K.nowPrice P m.priced
  obtain ⟨c, ac, cp⟩ := exists_between l
  obtain ⟨x, ⟨e⟩⟩ := m.valid.exists_rep v
  have high : Q.High c (K.ob x) := Q.high_iso (n.1 cp) e.symm
  have h := m.aligned_now x
  obtain ⟨f, ft, fst⟩ := m.exists_cut h c
  obtain ⟨i⟩ := (fst.iso (Q.cut_high high)).1
  have low := Q.low_iso n.2 (i ≪≫ e).symm
  obtain ⟨g, gt, snd⟩ := m.exists_cut (h.upper f) q
  obtain ⟨j⟩ := (snd.iso (Q.cut_low low)).2
  refine ⟨_, ⟨j ≪≫ i ≪≫ e⟩, ?_⟩
  filter_upwards [ft.eventually (lt_mem_nhds ac), gt.eventually (gt_mem_nhds r)] with i l r
  exact ⟨(P i).high_ge (((P i).cut ..).high_B
      ((P i).high_mono ((P i).upper_high ..) l.le)),
    (P i).low_mono ((P i).lower_low ..) r.le⟩

variable {I M V : Type} {U : UFrame I}

section

variable {cs ds : I → DGCat.{0}} [∀ i, Stable (cs i)] [∀ i, Stable (ds i)]
  {K : BUP U cs} {L : BUP U ds}
  {C D : DGCat.{0}}

lemma ReadFunds.wage'
    {x : K.cat.Obj → ℝ} {p : ∀ i, (cs i).Obj → ℝ}
    (h : ReadFunds K x p) (iso : IsoFunds x)
    {v : K.cat.Obj} {z : K.pre.Obj} (rep : K.ob z ≅ v) :
    Tendsto (fun i => p i (z.val i)) U.f (𝓝 (x v)) :=
  iso rep ▸ h.wage z

/-- Target earnings are a pointwise limit through a sample. -/
lemma ReadFunds.sample
    {x : L.cat.Obj → ℝ} {p : ∀ i, (ds i).Obj → ℝ}
    (h : ReadFunds L x p) (iso : IsoFunds x)
    {fx : C ⟶ K.cat} {fy : D ⟶ L.cat}
    {b : Nick M C D} {s : ∀ i, Set (Nick M (cs i) (ds i))}
    (sample : Gift.Sample K L fx fy b s)
    {v : C.Obj} {z : K.pre.Obj} (rep : K.ob z ≅ fx.obj v) :
    ∃ earn : I → ℝ, Tendsto earn U.f (𝓝 (x (fy.obj (b.tgt.ob v)))) ∧
      ∀ᶠ i in U.f, ∃ c ∈ s i, earn i = p i (c.tgt.ob (z.val i)) := by
  obtain ⟨top, path, sq, drop, event⟩ := sample
  let e : L.ob (path.tgt.ob z) ≅ fy.obj (b.tgt.ob v) :=
    tgtIsoMod drop (DMap.hMk _) (DMap.hMk _) z ≪≫
    top.tgt.h.mapIso rep ≪≫ (tgtIso sq v).symm
  refine ⟨_, h.wage' iso e, ?_⟩
  filter_upwards [h.rows, event] with i inv move
  obtain ⟨c, hc, h⟩ := move
  exact ⟨c, hc, inv (tgtIsoMod h (K.eval i).hArr (L.eval i).hArr z)⟩

variable [BUP.Law] [U.CI] [Stable C]

/-- Rank along a full cash-arrow path is a pointwise limit through a sample. -/
lemma sample_rank
    {P : Price C.triCat} {Q : ∀ i, Price (cs i).triCat}
    {fx : C ⟶ K.cat}
    (m : K.MatchesNow Q) (d : P.Display (K.nowPrice Q m.priced) fx.h)
    {b : Nick M C C} {s : ∀ i, Set (Nick M (cs i) (cs i))}
    (sample : Gift.Sample K K fx fx b s)
    {v : C.Obj} {z : K.pre.Obj} (rep : K.ob z ≅ fx.obj v)
    (w : M) (j : ℕ) (p : ℝ) :
    ∃ rank : I → ℝ, Tendsto rank U.f (𝓝 (ρ P (cashBow w b) j p v)) ∧
      ∀ᶠ i in U.f, ∃ c ∈ s i, rank i = ρ (Q i) (cashBow w c) j p (z.val i) := by
  obtain ⟨top, path, sq, drop, event⟩ := sample
  have := m.valid.pre_stable
  have mate := ((tracks drop w).iso (DMap.hMk _)).path rep j
  rw [←(tracks sq w).display d v, ρ, ←mate.rk]
  refine ⟨_, m.tendsto_rk .., ?_⟩
  filter_upwards [event] with i move
  obtain ⟨c, hc, h⟩ := move
  have mate := ((tracks h w).iso (K.eval i).hArr).path
    (X := z) (Iso.refl _) j
  exact ⟨c, hc, mate.rk _ _⟩

end

variable {xs ys : I → Dial}
  {v : ∀ i, Parcel M (xs i) (ys i)} {t : Terms M V}
  {d : I → Set (Task M)}
  {p : ∀ i, V → (xs i).C.Obj → ℝ} {q : ∀ i, V → (ys i).C.Obj → ℝ}

lemma Stocked.beam (s : Stocked U v t d p q)
    {τ : Task M} (ht : τ ∈ t.domain)
    {w : V} (hw : w ∈ t.ok) (hl : w ∈ t.light)
    (y : ℚ) :
    ∃ R c, ∀ᶠ i in U.f, ∀ b ∈ (v i τ).T y, BareBeam (heights (xs i)) t.grid (cashBow τ.mask b)
      (p i w) (v i τ).rate R c (1/8) := by
  obtain ⟨k, hk, mass⟩ := s.bounded hw hl
  obtain ⟨C, power⟩ := s.power ht
  refine ⟨C * (τ.a + |(y:ℝ) - τ.label|), cost t.grid.s*k, ?_⟩
  filter_upwards [s.rows, s.covers ht, s.ready, mass, power]
    with i c hτ ready bill mp
  intro b hb
  obtain ⟨m, hg, hR, run⟩ := mp
  obtain ⟨_, e⟩ := run _ _ hb
  have beacon := c.flare hτ hw hl y _ hb
  apply (e.bareBeam hg ready bill.1 hk bill.2 beacon).restrict _ le_rfl
  exact mul_le_mul_of_nonneg_right hR (add_nonneg e.aperture (abs_nonneg _))

variable {K : BUP U (fun i => (xs i).C)} {L : BUP U (fun i => (ys i).C)}
  {C : DGCat.{0}} {e : K.cat ⟶ C}
  {x : V → K.cat.Obj → ℝ} {y : V → L.cat.Obj → ℝ}
  {X Y : Dial} {fx : X.C ⟶ K.cat} {fy : Y.C ⟶ L.cat}
  {u : Parcel M X Y}

lemma empty {x y} (h : ¬ t.domain.Nonempty) : Cargo u t x y where
  xSpire _ _ _ _ _ _ := by
    refine ⟨Polynomial.C _, by simp, Polynomial.eval_C, ?_⟩
    rintro a val ⟨τ, mem, _⟩
    exact (h ⟨τ, mem.1⟩).elim
  ySpire _ _ _ _ _ _ _ _ _ := by
    refine ⟨Polynomial.C _, by simp, Polynomial.eval_C, ?_⟩
    rintro a val ⟨τ, mem, _⟩
    exact (h ⟨τ, mem.1⟩).elim
  flare {τ} mem := (h ⟨τ, mem⟩).elim

variable [BUP.Law] [U.CI]

lemma Stipple.scan
    (s : Stipple K L e v t x y)
    (leg : ∀ τ ∈ t.domain, (u τ).Scan (fun i => v i τ) K L fx fy) :
    Cargo u t (fun w => x w ∘ fx.obj) (fun w => y w ∘ fy.obj) := by
  obtain ⟨d, p, q, stock, recog⟩ := s.recognized
  by_cases ne : t.domain.Nonempty
  swap
  · exact Cargo.empty ne
  have valid := ((leg _ ne.some_mem).showX.fare (imag 1)).valid
  constructor
  · intro Ω l slope w hw o
    obtain ⟨z, ⟨rep⟩⟩ := valid.exists_rep (fx.obj o)
    have iso := (s.grows hw).invariant
    have recX := (recog _ hw).1
    apply Spire.of_limit
      (stock.rows.mono fun i c => c.xSpire Ω l slope hw (z.val i))
      (recX.wage' iso rep)
    rintro a val ⟨τ, mem, rfl, b, hb, rfl⟩
    have g := leg τ mem.1
    obtain ⟨fee, earn, m⟩ := recX.sample iso (g.T hb) rep
    refine ⟨_, g.rate.mul earn, ?_⟩
    filter_upwards [stock.covers mem.1, m] with i e pay
    obtain ⟨c, hc, wage⟩ := pay
    exact ⟨τ, ⟨e, mem.2⟩, rfl, c, hc, congrArg (_ * ·) wage⟩
  · intro Ω l slope w w' hw hw' avg o
    obtain ⟨z, ⟨rep⟩⟩ := valid.exists_rep (fx.obj o)
    have iso := (s.grows hw').invariant
    apply Spire.of_limit
      (stock.rows.mono fun i c => c.ySpire Ω l slope hw hw' avg (z.val i))
      ((recog _ hw').1.wage' iso rep)
    rintro a val ⟨τ, mem, rfl, b, hb, rfl⟩
    have g := leg τ mem.1
    obtain ⟨fee, earn, m⟩ := (recog _ hw).2.sample (s.invariant hw) (g.S hb) rep
    refine ⟨_, g.rate.mul earn, ?_⟩
    filter_upwards [stock.covers mem.1, m] with i e pay
    obtain ⟨c, hc, wage⟩ := pay
    exact ⟨τ, ⟨e, mem.2⟩, rfl, c, hc, congrArg (_ * ·) wage⟩
  · intro τ ht w hw hl label b hb
    have g := leg τ ht
    obtain ⟨R, c, beam⟩ := stock.beam ht hw hl label
    refine ⟨R, c, ?_⟩
    intro i j hj big a o narrow
    have m := g.showX.fare (imag (t.grid.b^i))
    have disp := displays (g.showX.shows (imag (t.grid.b^i)))
    obtain ⟨z, ⟨rep⟩, wider⟩ := snow m (a := a+1/8) (b := a+1-1/8)
      (by linarith) (by linarith) ⟨disp.ge_iff.mpr narrow.1, disp.low narrow.2⟩
    have earn := (recog _ hw).1.wage' (s.grows hw).invariant rep
    obtain ⟨r, rank, move⟩ := sample_rank m disp (g.T hb) rep τ.mask j a
    apply le_of_tendsto_of_tendsto earn.abs
      ((tendsto_const_nhds.mul (g.rate.pow j)).mul rank)
    filter_upwards [beam, wider, move] with k beam wider step
    obtain ⟨b, hb, eq⟩ := step
    rw [eq]
    exact beam b hb i j hj big wider

lemma Stipple.returns
    (s : Stipple K L e v t x y)
    (r : Returns t.domain v K L e u fx fy) :
    Cargo u t (fun w => x w ∘ fx.obj) (fun w => y w ∘ fy.obj) := by
  induction r with
  | scan g => exact s.scan g
  | @step _ _ _ _ _ _ _ f j a b _ _ sq leg _ ih =>
    have c := ih.step
      (fun _ hw => (s.grows hw).pre sq)
      (fun _ hw => (s.invariant hw).pre _)
      leg
    refine c.congr ?_ ?_
    · intro w hw; funext z
      exact (s.grows hw).invariant (DMap.objComp a f z).symm
    · intro w hw; funext z
      exact s.invariant hw (DMap.objComp b j z).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Cargo
