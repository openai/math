module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TapeArc
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.Sb.BoxPlusRank
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic

/-!
# Generic thin jets near a compact set of constant behavior
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio

open Combinatorics.Langlands
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] (c : Trio) {X Y Z : c.B.R.N}

abbrev bead (w : NNReal) (f : Profile c.T.K) (x : c.S.pred X) :=
  (c.tape.page f).jet w x

abbrev fill (w : NNReal) (f : Profile c.T.K) (y : c.S.pred X) :=
  c.S.ten.cyl (c.wire w) y ⊔ (c.tape.page f).den w X

def fee (w) (f : Profile c.T.K) (x y : c.S.pred X) :=
  gap (c.bead w f x) (c.fill w f y)

variable [WindowCore] {w : NNReal} {f g : Profile c.T.K}

lemma bead_le (hf : f.mass ≤ w) (le : g ≤ f) (x : c.S.pred X) :
    c.bead w f x ≤ c.bead w g x :=
  le_sup_left.trans_eq (c.tape.page_restrict le hf x)

lemma raw_fill (w : NNReal) (f : Profile c.T.K) (y : c.S.pred X) :
    c.lvl.D.sub.incl (c.fill w f y) =
      (c.lvl.D.sub.incl y).boxPlus (c.atlas.label.kernel w f) := by
  rw [fill,c.lvl.D.sub.incl.app_sup,WireSys.Emb.app_cyl,c.tape.inclDen,c.B.R.wires_cyl]
  rfl

lemma fill_sup (w : NNReal) (f g : Profile c.T.K) (y : c.S.pred X) :
    c.fill w (f ⊔ g) y = c.fill w f y ⊓ c.fill w g y := by
  have ker : c.atlas.label.kernel w (f ⊔ g) =
      c.atlas.label.kernel w f ⊓ c.atlas.label.kernel w g :=
    (LevelSourceAPI.good c.tape).ker_sup w.2 f g
  apply c.lvl.D.sub.incl.injective
  rw [c.lvl.D.sub.incl.app_inf,c.raw_fill,c.raw_fill,c.raw_fill,
    ker]
  exact Sb.boxPlus_inf ..

lemma subadd (h : (f ⊔ g).mass ≤ w) (x y : c.S.pred X) :
    c.fee w (f ⊔ g) x y ≤ c.fee w f x y + c.fee w g x y := by
  rw [fee,c.fill_sup]
  exact (gap_mono_left (le_inf (c.bead_le h le_sup_left _) (c.bead_le h le_sup_right _)) _).trans
    (gap_inf₂ ..)

open Jet Tower.Level.IsTape in
lemma local_fee (x : c.S.pred X) (ε : ℝ) (he : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : c.T.Z), ∃ a : ℝ, 0 < a ∧
      ∀ {w : NNReal} {f : Profile c.T.K} {z}, f.mass ≤ w → f.Thin U a z →
        c.fee w f x (c.lvl.D.action.act z x) ≤ f.mass * ε := by
  obtain ⟨U,hU,a,ha,k⟩ := c.tape.generic.thin (wire_core x) ε he
  refine ⟨U,hU,a,ha,fun {w f z} hw ht => ?_⟩
  have h := k (P₀ := .tape) (z := z) (show 0 ≤ f from bot_le) hw (by rwa [tsub_zero])
  have v : Port.tape (L := 1/50) |>.Valid w := w.2
  rw [tsub_zero, c.tape.generic.layer_zero v, grCut, c.tape.generic.D_zero v,
    inf_top_eq, c.atlas.mult,one_mul, ← c.lvl.eval_eq_act,c.lvl.D.eval_incl] at h
  refine (gap_le_rdist ..).trans ?_
  change dist (c.bead w f x) _ ≤ _
  rw [← c.lvl.D.sub.incl.dist_app,c.raw_fill,bead,c.tape.inclPageJet hw]
  exact h

open Set Profile in
lemma neighborhood_fee (x y : c.S.pred X)
    (K : Set c.T.Z) (hc : IsCompact K) (hne : K.Nonempty)
    (hy : ∀ z ∈ K, c.lvl.D.action.act z x = y) (ε : ℝ) (he : 0 < ε) :
    ∃ S, IsOpen S ∧ K ⊆ S ∧ ∃ a : ℝ, 0 < a ∧
      ∀ {w : NNReal} {f : Profile c.T.K}, f.mass ≤ w →
        Function.support f ⊆ S → (∀ z, f z ≤ a) → c.fee w f x y ≤ f.mass * ε := by
  obtain ⟨U,hU,a,ha,k⟩ := c.local_fee x ε he
  let P (T : Set c.T.Z) := ∃ S, IsOpen S ∧ T ⊆ S ∧
    ∀ {w : NNReal} {f : Profile c.T.K}, f.mass ≤ w →
      Function.support f ⊆ S → (∀ z, f z ≤ a) → c.fee w f x y ≤ f.mass * ε
  suffices P K from
    let ⟨_,o,i,h⟩ := this
    ⟨_,o,i,a,ha,h⟩
  have mono {T V} (h : T ⊆ V) : P V → P T :=
    fun ⟨_,o,i,g⟩ => ⟨_,o,h.trans i,g⟩
  have near z (hz : z ∈ K) : ∃ V ∈ 𝓝 z, P V := by
    have h : {u | u * z⁻¹ ∈ U} ∈ 𝓝 z :=
      (continuous_id.mul continuous_const).continuousAt (by simpa using hU)
    obtain ⟨V,i,o,m⟩ := mem_nhds_iff.mp h
    exact ⟨V,o.mem_nhds m,V,o,subset_rfl,fun hw hs hb =>
      hy z hz ▸ k hw ⟨hs.trans i,hb⟩⟩
  refine hc.induction_on (p := P) ?_ (@mono) ?_ ?_
  · obtain ⟨_,_,h⟩ := near _ hne.some_mem
    exact mono (empty_subset _) h
  · rintro _ _ ⟨S,o,i,s⟩ ⟨T,o',j,t⟩
    refine ⟨_,o.union o',union_subset_union i j,fun {w f} hf hs hb => ?_⟩
    let g := f.restrict o.measurableSet
    let v := f.restrict o.measurableSet.compl
    have eq : g ⊔ v = f := by ext z; by_cases h : z ∈ S <;> simp [g,v,h]
    have dj : g ⊓ v = 0 := by ext z; by_cases h : z ∈ S <;> simp [g,v,h]
    have lg : g ≤ f := le_sup_left.trans eq.le
    have lv : v ≤ f := le_sup_right.trans eq.le
    have mass := mass_sup_add_mass_inf g v
    rw [dj,mass_zero,add_zero] at mass
    rw [← eq,mass,add_mul]
    refine (c.subadd (by rwa [eq]) x y).trans (add_le_add
      (s ((mass_le_mass lg).trans hf) ?_ (fun z => (lg z).trans (hb z)))
      (t ((mass_le_mass lv).trans hf) ?_ (fun z => (lv z).trans (hb z))))
    · simp [g]
    · rw [coe_restrict,support_indicator]
      exact fun _ hu => (hs hu.2).resolve_left hu.1
  · intro z hz
    obtain ⟨_,o,h⟩ := near z hz
    exact ⟨_,mem_nhdsWithin_of_mem_nhds o,h⟩

lemma tight_bill (hw : f.mass = w) {x y : c.S.pred X} (hy : rk x = rk y) :
    dist (c.tape.jet w f x) (c.S.ten.cyl (c.wire w) y) = 2 * c.fee w f x y := by
  have h := c.tape.tapeReady hw.le
  have e := h.den_bot hw X
  have k := h.rk_wCut x
  have rkEq : rk (c.tape.jet w f x) = rk (c.S.ten.cyl (c.wire w) y) := by
    rw [← c.tape.tapeArc_wCut,k,e,c.S.rk_bot,add_zero,c.S.rk_cyl,h.mass,hy]
    change _ * f.mass * _ = _
    rw [hw,mul_comm _ (rk y)]
  rw [Arc.den,c.tape.tapeArc_kernel] at e
  rw [fee,fill,show (c.tape.page f).den w X = ⊥ from e,sup_bot_eq]
  change rdist (c.tape.jet w f x) (c.S.ten.cyl _ y) = 2 * gap (c.tape.jet w f x) _
  rw [rdist_eq,gap_eq]
  linarith only [rkEq,rk_sup_add_rk_inf (c.tape.jet w f x) (c.S.ten.cyl _ y)]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio
