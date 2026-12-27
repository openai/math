module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PuffDye
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Vapor.Rain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardJetAccessor


@[expose] public section
noncomputable section

/-! ## Column and drizzle rules -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Tray Leg.Card Log Module
open scoped ObjLinear

variable {C : Context} {W : WX C}
variable {ps qs : List (Cut W.T)} {x : W.I} {c : ℝ}

namespace Ward

variable (h : W.Ward ps x c)
variable {a b : ℝ} {τ : ℕ} (k : W.Chamber ps x a b τ)
variable (p : Nat.Primes) (r : W.Rear) (V : Primary)

lemma reads_col (v : V.dR p) :
    Reads (k.action p r) (solo _) (k.pos p r V c)
      ((h.jetRear r V p).col v) (Vapor.col V a b τ c v) := by
  rw [jetRear_eq]
  exact h.bow_col p r V k v

lemma reads_row (l : Dual ℚ_[p] (V.dR p)) :
    Reads (k.action p r) (k.pos p r V c) (solo _)
      ((h.jetRear r V p).row l) (Vapor.row V a b τ c l) := by
  rw [jetRear_eq]
  exact h.bow_row p r V k l

lemma puff (v : V.dR p) (z : V.obj.ι → Brume p)
    (e : Vapor.RepCol V a b τ c v z) :
    (k.berth.core r).TraceF (k.berth.body r (.ins (.plus V) x c))
      ((h.jetRear r V p).col v)
      (fun i n => (probe% W p i n).sense.puff (.ins (.plus V) x c) (r.bg i)
        (by simp) (k.moored _) z) :=
  k.trace_puff p r (h.reads_col k p r V v) z e

lemma waft (v : Dual ℚ_[p] (V.dR p)) (z : V.obj.ι → Brume p)
    (e : Vapor.RepRow V a b τ c v z) :
    (k.berth.body r (.ins (.plus V) x c)).TraceF (k.berth.core r)
      ((h.jetRear r V p).row v)
      (fun i n => (probe% W p i n).sense.waft (.ins (.plus V) x c) (r.bg i)
        (by simp) (k.moored _) z) :=
  k.trace_waft p r (h.reads_row k p r V v) z e

variable (h' : W.Ward qs x c) (t : W.station.Restr ps qs)

private lemma short (z : Vapor p a b τ) : Vapor.shorten le_rfl le_rfl z = z := by
  have e : Vapor.shorten le_rfl le_rfl = AlgHom.id ℚ_[p] (Vapor p a b τ) :=
    Vapor.hom_ext fun z => Vapor.shorten_of _ _ _
  rw [e]
  rfl

lemma res_same (k' : W.Chamber qs x a b τ) (z : Vapor p a b τ) :
    k.action p r z ≫ k'.berth.reCore p r t = k'.berth.reCore p r t ≫ k'.action p r z := by
  simpa only [short] using k.res_action p r k' t le_rfl le_rfl z

/-- Row system compatible with slot restriction. -/
lemma res_row (l : Dual ℚ_[p] (V.dR p)) :
    (h.jetRear r V p).row l ≫ resF p h'.orderly t r.valid =
      resF p h'.orderly t (r.voice_ok V x c h'.toHolster.light) ≫ (h'.jetRear r V p).row l := by
  obtain ⟨a, τ, k, k'⟩ := h.common h'
  refine (h.reads_row k p r V l).square (h'.reads_row k' p r V l)
    (k'.berth.reCore p r t) (fun _ => k.berth.res_ι ..) (fun _ => ?_)
    (fun _ _ => res_same k p r t k' _)
  exact (Category.comp_id _).trans (Category.id_comp _).symm

lemma res_col (v : V.dR p) :
    (h.jetRear r V p).col v ≫ resF p h'.orderly t (r.voice_ok V x c h'.toHolster.light) =
      resF p h'.orderly t r.valid ≫ (h'.jetRear r V p).col v := by
  obtain ⟨a, τ, k, k'⟩ := h.common h'
  refine (h.reads_col k p r V v).square (h'.reads_col k' p r V v)
    (k'.berth.reCore p r t) (fun _ => ?_) (fun _ => k.berth.res_π ..)
    (fun _ _ => res_same k p r t k' _)
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end Ward

namespace Chamber
open Common Hodge
variable {a b : ℝ} {τ : ℕ} (h : W.Chamber ps x a b τ) (p : Nat.Primes)

/-- Jet algebra action. -/
def drizzle : GJet p τ →ₐ[ℚ_[p]] End (W.stageF p ps Rear.solo.word) :=
  (h.action p .solo).comp (Vapor.ofG p a b τ)

lemma trace_drizzle (z : GJet p τ) (u : Brume p)
    (e : Vapor.ofG p a b τ z = Vapor.of p a b τ u) :
    (h.berth.core .solo).TraceF (h.berth.core .solo) (h.drizzle p z)
      (h.berth.spray p .solo u) := by
  rw [drizzle, AlgHom.comp_apply, e]
  exact h.trace_action p .solo u

open Filter Topology in
lemma small_drizzle :
    ∀ᶠ z in 𝓝 (0 : GJet p τ), (W.shelf ps 1).PaidFi (W.shelf ps 1) p (h.drizzle p z) :=
  (Vapor.ofG_small p a b τ).mono fun z hz =>
    let ⟨u, e⟩ := hz
    let ⟨_, r, _⟩ := h.trace_drizzle p z u e
    ⟨_, r⟩

lemma res_drizzle {υ : ℕ} (l : υ ≤ τ) (k : W.Chamber qs x a b υ)
    (r : W.station.Restr ps qs) (z : GJet p τ) :
    h.drizzle p z ≫ k.berth.reCore p .solo r =
      k.berth.reCore p .solo r ≫ k.drizzle p (GJet.trunc l z) := by
  simpa only [drizzle, AlgHom.comp_apply, Vapor.shorten_ofG] using
    h.res_action p .solo k r le_rfl l (Vapor.ofG p a b τ z)

end Chamber
end BSD.P4.WX

/-!
## Reading global coefficients on a chamber
-/

namespace BSD.P4.WX

open _root_.CategoryTheory CategoryTheory P2 SharedCat Tray Leg.Card Log Module Common Hodge
open scoped ObjLinear

private lemma tint_right {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
    {p : Nat.Primes} {w v : Wrd I}
    (S : Sense R p I) (ps : List (Cut (STw p I))) (x : I) (bg : Option (Wrd I))
    (F : Matrix v.ι w.ι ℤ) (M : Matrix v.ι w.ι (Brume p))
    (g : WOp (w.onRight bg) (v.onRight bg))
    (d : S.Dyed x w v F M) (eq : g = (WAtom.coeff w v F).op.onRight bg)
    (e : g.Ready S) (le) :
    S.Tints x ((g.eval S ps).relax le).nat (WW.rightMat w v bg M) := by
  simp only [WAtom.op_eq, WOp.onRight_atom, WAtom.onRight_coeff] at eq
  subst g
  exact (d.right bg).coeff ps e

variable {C : Context} {W : WX C}
variable {ps : List (Cut W.T)} {x : W.I} {a b c d : ℝ} {τ : ℕ}

namespace Chamber

variable (h : W.Chamber ps x a b τ) (p : Nat.Primes)
variable {w v : Wrd W.I} {u : w.axes ⊆ {x}} {j : v.axes ⊆ {x}}

/-- Global operation with white matrix acts as expected. -/
lemma reads_coeff (r : W.Rear) (F : Matrix v.ι w.ι ℤ) (M : Matrix v.ι w.ι (Brume p))
    (g : ∀ i, WOp (r.actor w i) (r.actor v i))
    (t : ∀ i n, (probe% W p i n).sense.Dyed x w v F M)
    (eq : ∀ i, g i = (WAtom.coeff w v F).op.onRight (r.bg i))
    (hg : W.station.Works .glob 0 g) :
    Reads (h.action p r) (h.berth.deck p r w u) (h.berth.deck p r v j)
      (W.evalG0 (.towerPlus _ p) ps g) (M.map (Vapor.of p a b τ)) := by
  have s := hg.has.qslot (h.berth.body r w) (h.berth.body r v)
  refine h.reads_tints p r (tr_evalG0 s) (fun i n => ?_)
  exact tint_right _ _ _ _ _ _ _ (t i n) (eq i) ((hg.avail i).ready _) (opTip_le s p i n)

lemma reads_dew (F : Matrix v.ι w.ι ℤ) (M : Matrix v.ι w.ι (Brume p))
    (t : Brume.Dew p w v F M)
    (hg : W.station.Works .glob 0 (fun _ => (WAtom.coeff w v F).op)) :
    Reads (h.action p .solo) (h.berth.deck p .solo w u) (h.berth.deck p .solo v j)
      (W.evalG0 (.towerPlus _ p) ps (fun _ => (WAtom.coeff w v F).op))
      (M.map (Vapor.of p a b τ)) :=
  h.reads_coeff p .solo F M _ (fun _ _ => Sense.dyed_dew _ u j t) (fun _ => rfl) hg

variable (V : Primary)

lemma reads_cutoff (e : c ≤ d) :
    Reads (h.action p .solo) (h.pos p .solo V c) (h.pos p .solo V d)
      (W.evalG0 (.towerPlus _ p) ps (fun _ => WOp.cutoff (.plus V) x c d))
      ((Brume.asc p V c d).map (Vapor.of p a b τ)) :=
  h.reads_dew p _ _ (Brume.dew_asc p V e x)
    (Station.Ports.cutoff (.plus V) x (fun _ => c) (fun _ => d) (fun _ => e)
      (W.voice_ok V x c h.toHolster.light) (W.voice_ok V x d h.toHolster.light))

lemma reads_geo (A : Primary) (f : Coeff.GeoMap V.obj A.obj) (c : ℝ) :
    Reads (h.action p .solo) (h.pos p .solo V c) (h.pos p .solo A c)
      (W.evalG0 (.towerPlus _ p) ps (fun _ =>
        (WAtom.coeff (.ins (.plus V) x c) (.ins (.plus A) x c) f.matrix).op))
      ((Brume.geo p V A c f).map (Vapor.of p a b τ)) :=
  h.reads_dew p _ _ (Brume.dew_geo p V A c f x)
    (Station.Basic.geo (.atom (.plus V) ()) (.atom (.plus A) ()) x
      (Bound.Lin.const _ c) f (W.voice_ok V x c h.toHolster.light)
      (W.voice_ok A x c h.toHolster.light))

lemma reads_beta (c : ℝ) (k : V.obj.ι) :
    Reads (h.action p .solo) (solo _) (h.pos p .solo V c)
      (h.toHolster.beta x c V p k)
      ((Brume.beta p V c k).map (Vapor.of p a b τ)) := by
  erw [← h.berth.deck_one p]
  exact h.reads_solo p
    ⟨_, h.toHolster.rel_beta x c V p k, h.toHolster.test_betaFi x c V p k⟩
    (fun i n =>
      tint_right (probe% W p i n).sense _ x none _ _
        (WAtom.effective V x c k).op
        (Sense.dyed_dew _ (by simp) (by simp) (Brume.dew_beta p V c k x))
        (by rw [WAtom.effective, WAtom.col_nil]; rfl)
        ((WOp.effective_avail V x c k).ready _) _)

lemma reads_drizzle (z) :
    Reads (h.action p .solo) (solo _) (solo _)
      (h.drizzle p z) ((Vapor.ofG p a b τ z) • 1) :=
  Reads.act ..

lemma beta_drizzle (i : V.obj.ι) (l : Module.Dual ℚ_[p] (V.dR p)) :
    h.toHolster.beta x a V p i ≫
    W.evalG0 (.towerPlus _ p) ps (fun _ => WOp.cutoff (.plus V) x a b) ≫
    (h.ward.jet V p).row l =
      h.drizzle p (V.betaCoeff p τ l i) := by
  have t := (h.reads_beta p V a i).comp
    ((h.reads_cutoff p V h.le).comp (h.ward.reads_row h p .solo V l))
  refine t.eq (h.reads_drizzle p _) ?_
  rw [Matrix.mul_assoc, ← Matrix.map_mul, Brume.asc_beta p V h.le]
  exact Vapor.row_beta V le_rfl l i

/-- Formula in columns for a geometric map,
via GJet action. -/
lemma geo_drizzle (A : Primary) (f : Coeff.GeoMap V.obj A.obj) (v : V.dR p)
    {ι : Type*} [Fintype ι] (z : ι → AlgebraicClosure ℚ)
    (w : ι → A.dR p) (d : f.DRFormula v z w) :
    (h.ward.jet V p).col v ≫ W.evalG0 (.towerPlus _ p) ps
      (fun _ => (WAtom.coeff (.ins (.plus V) x b) (.ins (.plus A) x b) f.matrix).op) =
      ∑ i, (h.drizzle p (GJet.embed p τ (z i))) ≫ (h.ward.jet A p).col (w i) := by
  have r := (h.ward.reads_col h p .solo V v).comp (h.reads_geo p V A f b)
  have s := Reads.sum Finset.univ (fun i => (h.reads_drizzle p (GJet.embed p τ (z i))).comp
    (h.ward.reads_col h p .solo A (w i)))
  refine r.eq s ?_
  simp only [Matrix.mul_smul, Matrix.mul_one]
  exact Vapor.geo_col V A f le_rfl v z w d

end Chamber
end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
