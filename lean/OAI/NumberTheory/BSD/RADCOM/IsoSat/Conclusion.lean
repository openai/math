module
public import OAI.NumberTheory.BSD.RADCOM.IsoSat.Service
import OAI.NumberTheory.BSD.RADCOM.IsoSat.Transfer
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Domain
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Basic


noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.IsoSatProof
open Filter Topology Sheet Ultra

variable {ι : Type*} [Small.{1} ι] [UPTheory] {U : Ultrafilter ι}
variable {W : ι → Coh} {V : Coh} {L : Ultra U W V}
variable {α : Type} {vs : α → V.Place}

/-- Plot the approximating relations along diagonal selectors. At
constant selectors, the plot agrees eventually with the original
sequence. By choosing recovering representatives whenever possible,
also transfer rationality with degree lower bound. -/
theorem exists_plot (a : L.BLink) {r : ℕ → V.G.Cut}
    (hr : ∀ᶠ n in atTop, V.Host a.tgt (r n)) (d : ℝ) :
    ∃ X, Plot a X ∧ (∀ᶠ n in atTop, X (K n) = r n) ∧
    ∀ᶠ s in df U,
      (∀ᶠ n in atTop, V.Reg a.tgt (r n)) →
      (∀ c < d, ∀ᶠ n in atTop, c ≤ V.deg a.tgt (r n)) →
      V.Reg a.tgt (X s) ∧ d ≤ V.deg a.tgt (X s) := by
  have h (n : ℕ) :
      ∃ x, (V.Host a.tgt (r n) → a.g.Cut x (r n)) ∧
        (V.Reg a.tgt (r n) → a.Recover x (r n)) := by
    by_cases e : V.Reg a.tgt (r n)
    · obtain ⟨x,hx⟩ := a.exists_recover e
      exact ⟨x, fun _ => hx.cut, fun _ => hx⟩
    by_cases e' : V.Host a.tgt (r n)
    · have le := e'.le
      rw [a.eta_tgt] at le
      obtain ⟨x,hx⟩ := a.g.cut_surj le
      exact ⟨x, fun _ => hx, fun h => (e h).elim⟩
    exact ⟨⊥, fun h => (e' h).elim, fun h => (e h).elim⟩
  choose x cut recov using h
  let X (s : ι → ℕ) := a.g.cut (fun i => x (s i) i)
  refine ⟨X, ⟨fun i n => x n i ⊓ (a.g.src i).full, fun s => a.g.cut_restrict _⟩, ?_, ?_⟩
  · filter_upwards [hr] with n hn
    exact (a.g.cut_self (cut n hn).host).unique (cut n hn)
  refine imp fun reg => imp fun ge => ?_
  suffices ∀ᶠ s in df U, ∀ c < d, V.Reg a.tgt (X s) ∧ c ≤ V.deg a.tgt (X s) from
    this.mono fun _ hs => ⟨(hs _ (sub_one_lt d)).1,
      le_of_forall_lt_imp_le_of_dense fun c hc => (hs c hc).2⟩
  refine all_small fun c => imp fun hc => ?_
  obtain ⟨z,hc,hz⟩ := exists_between hc
  have aux : ∀ᶠ n in atTop, ∀ᶠ i in U,
      x n i ≤ (a.g.src i).full ∧ (W i).Reg (a.src i) (x n i) ∧
      c < (W i).deg (a.src i) (x n i) := by
    filter_upwards [reg, ge z hz] with n hreg hdeg
    have h := recov n hreg
    exact h.cut.host.and (h.ev.and (h.lim.eventually (lt_mem_nhds (hc.trans_le hdeg))))
  filter_upwards [diagonalFilter.single aux] with s hs
  have cut : a.g.Cut (fun i => x (s i) i) (X s) := a.g.cut_self (hs.mono fun _ => And.left)
  exact a.relax.lower_bound cut (hs.mono fun _ h => h.2.1) tendsto_const_nhds
    (hs.mono fun _ h => h.2.2.le)

omit [Small.{1} ι] [UPTheory] in
/-- Helper to reduce boilerplate for transfer from an eventual
agreement. -/
theorem obs_eq {T : Type*} {X : (ι → ℕ) → T} {r : ℕ → T} {z : ℝ}
    (h : ∀ᶠ n in atTop, X (K n) = r n) (f : T → ℝ)
    (obs : Obs U (fun s => f (X s))) (lim : Tendsto (fun n => f (r n)) atTop (𝓝 z)) :
    ∀ᶠ s in df U, f (X s) = z :=
  obs.eq (lim.congr' (h.mono fun _ hn => congrArg f hn.symm))

attribute [local wt] BLink.tgt_plus BLink.bundle_tgt Place.red_plus

open OAI.NumberTheory.HeckeWeil.AR
variable [L.FractionLaws] [L.CutLaws] [L.ArrowLaws] [L.PlaceLaws]
variable [∀ i, (W i).Strict] [V.Strict]

/-- Graph extraction with specialization. -/
theorem extract (places : ∀ k, ∃ v, L.Specializes v (vs k))
    (a b : L.BLink)
    {r : ℕ → V.G.Cut} (h : V.ApproxSpecIso vs a.tgt b.tgt r)
    {X} (hx : Plot (a.plus b) X) (agree : ∀ᶠ n in atTop, X (K n) = r n) :
    ∀ᶠ s in df U, ∃ f, V.SpecIso vs a.tgt b.tgt f ∧ f.graph = X s := by
  let A := V.η.ob a.tgt
  let B := V.η.ob b.tgt
  have red : ∀ᶠ s in df U, ∀ k t, 0 ≤ t →
      ∀ f, (f :ₒ A ⟶ B) → f.graph = X s →
      (vs k).Specializable t a.tgt b.tgt f ∧ ((vs k).shadow t a.tgt b.tgt f).Iso := by
    refine all_small fun k => all_small fun t => imp fun ht => ?_
    obtain ⟨v,p⟩ := places k
    have hp := hx.spec p ht
    let A' := (vs k).red t a.tgt
    let B' := (vs k).red t b.tgt
    let spec := (vs k).spec t (a.tgt ⊞ b.tgt)
    filter_upwards [
      obs_eq agree (fun x => V.charge ((A'.fst B').map (spec x)))
        (hp.map a (by wt)).obs (h.red_fst k ht),
      obs_eq agree (fun x => V.charge ((A'.snd B').map (spec x)))
        (hp.map b (by wt)).obs (h.red_snd k ht)
      ] with s hf hs f on graph
    have hd : V.d A' = V.d B' := by
      unfold A' B'
      rwₒ [Place.d_red, Place.d_red, h.rk]
    have host := hp.le s
    dsimp only [BLink.tgt_plus] at host
    rwₒ [Place.red_plus] at host
    have l := p.right.charge_spec_graph ht h.left h.right on
    rw [graph] at l
    obtain ⟨g,ong,grg,iso⟩ := exists_iso V.charge.loc ((vs k).tor_red ht _).strict
      ((vs k).tor_red ht _).strict hd host l hf hs
    have hg : (vs k).Specializes t a.tgt b.tgt f g :=
      ⟨ht,h.left,h.right,on,ong,by rw [grg, graph]⟩
    rw [hg.shadow]
    exact ⟨hg.specializable, iso⟩
  filter_upwards [
    red,
    obs_eq agree len hx.obs h.length,
    obs_eq agree (fun x => len ((A.fst B).map x)) (hx.map a (by wt)).obs h.fst,
    obs_eq agree (fun x => len ((A.snd B).map x)) (hx.map b (by wt)).obs h.snd
    ] with s red l hf hs
  have host := hx.le s
  rwₒ [BLink.tgt_plus, V.η.ob_plus] at host
  obtain ⟨f,on,graph,iso⟩ := exists_iso (Length.loc V.G) trivial trivial h.rk host l hf hs
  exact ⟨f, ⟨h.left, h.right, on, iso,
    fun k _ ht => (red k _ ht f on graph).1, fun k _ ht => (red k _ ht f on graph).2⟩,
    graph⟩

/-- Simultaneous transfer and assembly. -/
theorem sat (good : IsGoodUl U) (places : ∀ k, ∃ v, L.Specializes v (vs k)) :
    V.IsoSat vs := by
  constructor
  intro p I A B r h
  -- Represent both families.
  choose a ha using fun i => L.surj_tgt (h i).left
  choose b hb using fun i => L.surj_tgt (h i).right
  replace ha := funext ha
  replace hb := funext hb
  subst A
  subst B
  -- Plot the approximating relations.
  let ab (i) := (a i).plus (b i)
  choose X hx agree reg using fun i => exists_plot (ab i) (h i).host (V.d (a i).tgt)
  -- Transfer naturality hypotheses.
  let A (i) := V.η.ob (a i).tgt
  let B (i) := V.η.ob (b i).tgt
  have nat : ∀ᶠ s in df U, ∀ i j (f g : p.ga),
      (f.val :ₒ A i ⟶ A j) →
      (g.val :ₒ B i ⟶ B j) →
      (∀ᶠ n in atTop, (f.val ⊞ g.val).map (r i n) ≤ r j n) →
      (f.val ⊞ g.val).map (X i s) ≤ X j s := by
    refine all_small fun i => all_small fun j => all_small fun f => all_small fun g =>
      imp fun hf => imp fun hg => imp fun he => ?_
    refine ((hx i).map (ab j) (by wt)).distribute (hx j) ?_
    filter_upwards [agree i, agree j, he] with n hi hj hn
    rw [hi,hj]; exact hn
  let spec (k) (t) (i) := (vs k).spec t (ab i).tgt
  have red : ∀ᶠ s in df U, ∀ k t, 0 ≤ t → ∀ i j (f g : p.ca),
      (f.val :ₒ (vs k).red t (a i).tgt ⟶ (vs k).red t (a j).tgt) →
      (g.val :ₒ (vs k).red t (b i).tgt ⟶ (vs k).red t (b j).tgt) →
      (∀ᶠ n in atTop, (f.val ⊞ g.val).map (spec k t i (r i n)) ≤ spec k t j (r j n)) →
      (f.val ⊞ g.val).map (spec k t i (X i s)) ≤ spec k t j (X j s) := by
    refine all_small fun k => all_small fun t => imp fun ht =>
      all_small fun i => all_small fun j => all_small fun f => all_small fun g =>
      imp fun hf => imp fun hg => imp fun he => ?_
    obtain ⟨v,hv⟩ := places k
    refine (((hx i).spec hv ht).map (ab j) (by wt)).distribute ((hx j).spec hv ht) ?_
    filter_upwards [agree i, agree j, he] with n hi hj hn
    rw [hi,hj]; exact hn
  -- Transfer incidence hypotheses.
  have inc : ∀ᶠ s in df U, ∀ i (x y : p.gc),
      (∀ c < len x.val, ∀ᶠ n in atTop, c ≤ len (r i n ⊓ (A i).box (B i) x y)) →
      len x.val ≤ len (X i s ⊓ (A i).box (B i) x y) := by
    refine all_small fun i => all_small fun x => all_small fun y => imp fun he => ?_
    have host : (A i).box (B i) x y ≤ (V.η.ob (ab i).tgt).full := by wt
    refine ((hx i).inf (Plot.const _ host)).obs.ge fun c hc => ?_
    filter_upwards [agree i, he c hc] with n hi hn
    rw [hi]; exact hn
  -- Select!
  have iso : ∀ᶠ s in df U, ∀ i, ∃ f, V.SpecIso vs (a i).tgt (b i).tgt f ∧ f.graph = X i s :=
    all_small fun i => extract places _ _ (h i) (hx i) (agree i)
  have : (df U).NeBot := good.neBot_diagonalFilter _
  obtain ⟨s,iso,nat,red,inc,reg⟩ :=
    (iso.and (nat.and (red.and (inc.and (diagonalFilter.all_small reg))))).exists
  choose e iso graph using iso
  refine ⟨e, iso, ?_, ?_, ?_, ?_⟩
  · intro i j f g mf mg hf hg he
    have hi := (iso i).on
    have hj := (iso j).on
    symm
    rwₒ [← Arr.map_graph_le_iff, graph i, graph j]
    exact nat i j ⟨f,mf⟩ ⟨g,mg⟩ hf hg he
  · intro i j k t f g ht mf mg hf hg he
    symm
    rwₒ [← Arr.map_graph_le_iff, ← ((iso i).specializes k ht).graph,
      ← ((iso j).specializes k ht).graph, graph i, graph j]
    exact red k t ht i j ⟨f,mf⟩ ⟨g,mg⟩ hf hg he
  · intro i x y mx my hx _ hl he
    apply map_eq (iso i).on (iso i).iso hx.le hl
    rw [graph i]
    exact inc i ⟨x,mx⟩ ⟨y,my⟩ he
  · intro i hd hr hge
    obtain ⟨r',ge⟩ := reg i hr hge
    rw [← graph i] at r' ge
    have rat : V.Rational _ _ _ := ⟨(iso i).left, (iso i).right, (iso i).on, r'⟩
    have int := rat.pole_le_iff.mp (sub_nonpos.mpr ge)
    exact ⟨int, (int.isom (iso i).iso hd.ge).iso_lift⟩

omit [UPTheory] in
public theorem serviceProof : IsoSatService where
  sat _ good _ _ places := sat good places

end OAI.NumberTheory.BSD.RADCOM.Coh.IsoSatProof
