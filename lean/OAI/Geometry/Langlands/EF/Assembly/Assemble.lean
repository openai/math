module
public import OAI.Geometry.Langlands.EF.Assembly.Dispatch
import OAI.Geometry.Langlands.EF.TCGrid.Basic
import OAI.Geometry.Langlands.EF.DSLClosure

/-! Assembling the router and the worker via page dispatch and placement. -/

noncomputable section
namespace OAI.Geometry.Langlands.EF.Assembly

open Page Slot Outer

variable {s : Scale} {m p B : ℕ} {g : TCGrid}

variable {k : ℕ} {α : Type} [Bits α]

public structure Forecast (s : Scale) (m p B : ℕ) (g : TCGrid) : Prop where
  weather : Weather s B g
  horizon : Horizon s m p B g
  cost : g.cost (limit g.w) ≤ s.tiny 8
  count : p ≤ 2^(s.h^2)
  sparse : p ≤ pages s
  ports : 2 ≤ ports s

@[expose] public def Favorable (s : Scale) (k m : ℕ) : Prop :=
  ∀ (α : Type) [Bits α], width α ≤ s.tiny 3 / s.H →
    ∀ (p : Layout s (Rail s k × α)) (B : ℕ),
      B * (src s * s.Q) ≤ (k * 2 + 2) * s.e →
        ∃ g, Forecast s m p.count B g

open Filter in
@[expose] public def Forecasts : Prop :=
  ∀ (k L m : ℕ), 1 ≤ k → 100 ≤ L →
    ∀ᶠ n in atTop, Favorable ⟨L,n⟩ k m

private lemma shelves (r : Packing s B) (e : Node s ↪ Shelf s)
    (u : (i : Shelf s) → Ask s i.2.1.val → ℤ)
    (v : Node s → ℤ)
    (off : ∀ i, i ∉ Set.range e → u i (r.ask i) = 1)
    (hit : ∀ a, u (e a) (r.ask (e a)) = v a) :
    (∏ᶠ a, ∏ᶠ j, u (a,j) (r.1 a j)) = ∏ᶠ i, v i := by
  classical
  let := Fintype.ofFinite (Workers s)
  let := Fintype.ofFinite (Slot.Id s)
  simp only [finprod_eq_prod_of_fintype]
  refine (Fintype.prod_prod_type (fun i => u i (r.ask i))).symm.trans ?_
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e))
    (fun i _ hi => off i (by simpa using hi)), Finset.prod_map]
  exact Finset.prod_congr rfl fun i _ => hit i

variable (W : Worker s) (d : Dict s) (f : Requests s → Prog s)

private def Performs : Prop :=
  ∀ q, (∀ t, (q t).Valid) → ∀ file,
    W.run (file,f q) = ∏ᶠ t, (q t).eval W.codec d file

private lemma workers_eval (hf : Performs W d f)
    (l : Buckets s m p) (a : Pages s m p)
    (u : Manifest s l.bins) (r : Packing s l.bins)
    (ha : Serves l a.val u)
    (hr : ∃ e, Match l u r e) (z : Fin p → Packet s) :
    (∑ᶠ b, ∏ᶠ i,
      W.run (l.file (r.commands f) (stream W.codec.pkt z b) i, ((r.commands f) i).1))
      = a.val.contract d z := by
  obtain ⟨tail,pay⟩ := ha.payload
  obtain ⟨e,k⟩ := hr
  rw [← Bus.part_contract a.property W.codec z tail]
  apply finsum_congr
  intro b
  set file := l.file (r.commands f) (stream W.codec.pkt z b)
  refine (finprod_congr (fun i => hf (r.1 i) (fun t => k.valid (i,t)) (file i))).trans ?_
  refine shelves r e (fun i x => x.eval W.codec d (file i.1)) _ ?_ ?_
  · intro i miss
    have h : (r.ask i).1 = false := Bool.eq_false_iff.mpr (mt (k.on i).mp miss)
    simp [Ask.eval,h]
  · intro v
    apply Bus.Payload.eval _ ((k.header _).trans (ha.header v)) ((k.on _).mpr ⟨v,rfl⟩) ha.fits
    have h : (r.ask (e v)).buffer (file (e v).1) =
        u.buffer l v (stream W.codec.pkt z b) :=
      funext (k.buffer f _ v)
    rw [h]
    exact pay W.codec z b v

set_option synthInstance.maxSize 512

private lemma wire (hf : Rewire f) : Rewire (fun r : Packing s B => r.commands f) := by
  refine .pi fun i => .pair ?_ (.pi fun j => .pi fun t => ?_)
  · have h : Rewire (fun r : Packing s B => r.1 i) := (Rewire.eval i).comp .fst
    exact hf.comp h
  · exact (Rewire.eval (i,j,t)).comp .snd

private lemma ok (dp : Dispatch) (pl : Placement)
    (y : Layout s (Rail s k × α))
    (r : Router s m k α y W.codec.pkt W.run)
    (h : Forecast s m y.count r.layout.bins g) :
    r.kit.Good y m := by
  obtain ⟨u,su,hu⟩ := dp r.layout h.weather h.horizon
  obtain ⟨q,t,hq⟩ := pl r.layout h.weather su
  apply Kit.good_of_simulation _ _ h.count h.sparse h.ports
  intro d
  obtain ⟨f,z,hf⟩ := W.simulation d
  obtain ⟨j,tc,e⟩ := (t.rewire (wire f z)).rewire r.rewire
  refine ⟨_, tc.mono h.cost, ?_⟩
  intro dsc hd
  let a : Pages s m y.count := ⟨dsc,hd⟩
  have eq : j dsc = r.enc ((q a).commands f) := e a
  rw [eq]
  refine ⟨r.legal _, fun z => ?_⟩
  rw [r.eval]
  exact workers_eval W d f hf _ a _ _ (hu a) (hq a) _

open Filter in
public theorem claim_of (slot : Slot.Claim) (outer : Outer.Claim)
    (dp : Dispatch) (pl : Placement) (fc : Forecasts) :
    Assembly.Claim := by
  intro k L m hk hl
  refine ((slot L hl).and ((outer k L m hk hl).and (fc k L m hk hl))).mono ?_
  rintro n ⟨⟨W⟩,o,h⟩ α bits small div y
  obtain ⟨r⟩ := o α small div y _ _ W.tags
  obtain ⟨_,v⟩ := h α small y _ r.small
  exact ⟨_, _, _, ok W dp pl y r v⟩

end OAI.Geometry.Langlands.EF.Assembly
