module
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Reduction
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Charge
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.PlaceArr
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt
public import OAI.NumberTheory.BSD.RADCOM.IsoSat.Diagonal
public import OAI.NumberTheory.BSD.RADCOM.Cat.Box
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects

/-!
# Comparison isomorphisms: transfer tools

We extract new relations from a sequence of old ones by diagonal
selection inside the ultraproduct. Oxymoronically the *new* relations
include some old ones as special cases (at constant selectors); by
testing these we learn what holds at almost all selectors.

Here:
* transfer based on real-valued observables;
* recognizing iso graphs and incidence;
* closure properties of plots (cut-valued functions of diagonal selectors).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.IsoSatProof

open Filter Topology Sheet

variable {ι : Type*} {U : Ultrafilter ι}

/-- Our filter on selectors. -/
abbrev df (U : Ultrafilter ι) : Filter (ι → ℕ) := diagonalFilter U atTop

/-- Constant selector. -/
def K (n : ℕ) (_ : ι) := n

/-- Small conjunction. -/
theorem all_small {A : Type*} [Small.{0} A] {p : (ι → ℕ) → A → Prop}
    (h : ∀ a, ∀ᶠ s in df U, p s a) : ∀ᶠ s in df U, ∀ a, p s a := by
  exact diagonalFilter.all_small h

theorem imp {A : Prop} {p : (ι → ℕ) → Prop}
    (h : A → ∀ᶠ s in df U, p s) : ∀ᶠ s in df U, A → p s := by
  by_cases a : A
  · exact (h a).mono fun _ hs _ => hs
  · exact Eventually.of_forall fun _ b => (a b).elim

/-- Real-valued observable. -/
def Obs (U : Ultrafilter ι) (z : (ι → ℕ) → ℝ) : Prop :=
  ∃ x : ι → ℕ → ℝ, ∀ s, Tendsto (fun i => x i (s i)) U (𝓝 (z s))

variable {z w : (ι → ℕ) → ℝ}

theorem Obs.sub (h : Obs U z) (k : Obs U w) : Obs U (fun s => z s - w s) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  exact ⟨fun i n => x i n - y i n, fun s => (hx s).sub (hy s)⟩

theorem Obs.eq (h : Obs U z) {a : ℝ}
    (hz : Tendsto (fun n => z (K n)) atTop (𝓝 a)) :
    ∀ᶠ s in df U, z s = a := by
  obtain ⟨x,hx⟩ := h
  exact diagonalFilter.observable x hx hz

theorem Obs.ge (h : Obs U z) {a : ℝ}
    (hz : ∀ c < a, ∀ᶠ n in atTop, c ≤ z (K n)) :
    ∀ᶠ s in df U, a ≤ z s := by
  obtain ⟨x,hx⟩ := h
  suffices ∀ᶠ s in df U, ∀ c < a, c ≤ z s from
    this.mono fun _ hs => le_of_forall_lt_imp_le_of_dense hs
  refine all_small fun c => imp fun hc => ?_
  obtain ⟨d,hd,hd'⟩ := exists_between hc
  have h : ∀ᶠ n in atTop, ∀ᶠ i in U, c < x i n :=
    (hz d hd').mono fun n hn => (hx (K n)).eventually (lt_mem_nhds (hd.trans_le hn))
  filter_upwards [diagonalFilter.single h] with s hs
  exact ge_of_tendsto (hx s) (hs.mono fun _ hi => le_of_lt hi)

variable {C : Sheet}

theorem transfer_le (ℓ : C.LocLen) [ℓ.Strict] {X Y : (ι → ℕ) → C.Cut}
    (hl : ∀ s, ℓ.Local (X s))
    (hx : Obs U (fun s => ℓ (X s))) (hi : Obs U (fun s => ℓ (X s ⊓ Y s)))
    (hxy : ∀ᶠ n in atTop, X (K n) ≤ Y (K n)) :
    ∀ᶠ s in df U, X s ≤ Y s := by
  have h : Obs U (fun s => ℓ.gap (X s) (Y s)) := hx.sub hi
  refine (h.eq (a := 0) (tendsto_const_nhds.congr' ?_)).mono fun s hs =>
    (ℓ.gap_eq_zero (hl s)).mp hs
  exact hxy.mono fun n hn => ((ℓ.gap_eq_zero (hl (K n))).mpr hn).symm

open Arr Ob

theorem exists_iso (ℓ : C.LocLen) [ℓ.Strict] {A B : C.Ob}
    (ha : ℓ.Local A.full) (hb : ℓ.Local B.full)
    (hab : ℓ.obj A = ℓ.obj B)
    {R : C.Cut} (hr : R ≤ (A ⊞ B).full)
    (hlen : ℓ R = ℓ.obj A) (hfst : ℓ ((A.fst B).map R) = ℓ.obj A)
    (hsnd : ℓ ((A.snd B).map R) = ℓ.obj B) :
    ∃ f, (f :ₒ A ⟶ B) ∧ f.graph = R ∧ f.Iso := by
  have hl := (ha.plus hb).of_le hr
  have hg : A.IsGraph B R := by
    refine ⟨hr, ℓ.eq_of_le ha (by wt) hfst.ge, ?_⟩
    have hk : R ⊓ (A.fst B).ker = ⊥ := by
      apply (ℓ.eq_zero_iff hl.inf_left).mp
      have h := ℓ.map (A.fst B) hl (by wt)
      rw [hlen, hfst] at h
      exact (add_eq_left.mp h)
    have hz : (A.inr B).map ((A.inr B).comap R) = ⊥ := by
      rw [Arr.map_comap, im_inr, ← ker_fst, inf_comm, hk]
    rwₒ [Arr.map_eq_bot_iff, ker_inr] at hz
    exact le_bot_iff.mp hz
  obtain ⟨f,hf,hg⟩ := hg.exists_arr
  refine ⟨f,hf,hg,?_⟩
  have he : ℓ.arr f = ℓ.obj B := by
    rw [LocLen.arr, im_via_graph, hg, hf.src, hf.tgt]
    exact hsnd
  refine ⟨ℓ.mono_of_le (by rw [hf.src]; exact ha) ?_,
    ℓ.epi_of_le (by rw [hf.tgt]; exact hb) ?_⟩
  · rw [hf.src, hab, he]
  · rw [hf.tgt, he]

open OAI.NumberTheory.HeckeWeil.AR

theorem map_eq [C.Length] [C.Ranked] {A B : C.Ob} {f : C.Arr}
    (hf : f :ₒ A ⟶ B) (hi : f.Iso)
    {X Y : C.Cut} (hx : X ≤ A.full)
    (hl : len X = len Y) (h : len X ≤ len (f.graph ⊓ A.box B X Y)) :
    f.map X = Y := by
  rwₒ [graph, ← Arr.map_comap] at h
  have hmono := f.src.iso_id.mono.pair_left f
  rwₒ [hmono.len_map, comap_pair_box, Ob.comap_id, hf.src, inf_eq_left.mpr hx] at h
  have he : X ⊓ f.comap Y = X :=
    (Length.loc C).eq_of_le trivial inf_le_left h
  apply (Length.loc C).eq_of_le trivial
  · rw [map_le_iff_inf_le_comap]
    exact inf_le_of_left_le (inf_eq_left.mp he)
  · change len Y ≤ len (f.map X)
    rwₒ [hi.mono.len_map, hl]

/-! ## Plots -/

open Ultra

variable [Small.{1} ι] [UPTheory]
variable {W : ι → Coh} {V : Coh} {L : Ultra U W V}
variable {a b : L.BLink}

/-- A generic cut valued function of selectors descending from representatives. -/
def Plot (a : L.BLink) (X : (ι → ℕ) → V.G.Cut) : Prop :=
  ∃ x : ∀ i, ℕ → (W i).G.Cut, ∀ s, a.g.Cut (fun i => x i (s i)) (X s)

namespace Plot

variable {X Y : (ι → ℕ) → V.G.Cut}

theorem le (hx : Plot a X) (s : ι → ℕ) : X s ≤ (V.η.ob a.tgt).full := by
  obtain ⟨x,hx⟩ := hx
  rw [a.eta_tgt]
  exact (hx s).le_full

theorem obs (hx : Plot a X) : Obs U (fun s => len (X s)) := by
  obtain ⟨x,hx⟩ := hx
  exact ⟨fun i n => len (x i n), fun s => (hx s).len⟩

theorem const (a : L.BLink) {Z : V.G.Cut} (hz : Z ≤ (V.η.ob a.tgt).full) :
    Plot a (fun _ => Z) := by
  rw [a.eta_tgt] at hz
  obtain ⟨z,hz⟩ := a.g.cut_surj hz
  exact ⟨fun i _ => z i, fun _ => hz⟩

theorem inf (hx : Plot a X) (hy : Plot a Y) : Plot a (fun s => X s ⊓ Y s) := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  exact ⟨fun i n => x i n ⊓ y i n, fun s => (hx s).inf (hy s)⟩

theorem distribute (hx : Plot a X) (hy : Plot a Y)
    (h : ∀ᶠ n in atTop, X (K n) ≤ Y (K n)) :
    ∀ᶠ s in df U, X s ≤ Y s :=
  transfer_le (Length.loc V.G) (fun _ => trivial) hx.obs (hx.inf hy).obs h

/-- Map through any fixed arrow (lift its graph and use lattice operations). -/
theorem map (hx : Plot a X) (b : L.BLink) {f : V.G.Arr}
    (hf : f :ₒ V.η.ob a.tgt ⟶ V.η.ob b.tgt) :
    Plot b (fun s => f.map (X s)) := by
  obtain ⟨x,hx⟩ := hx
  rw [a.eta_tgt, b.eta_tgt] at hf
  obtain ⟨g,hg⟩ := (a.g.plus b.g).cut_surj hf.graph_le_full
  refine ⟨fun i n => ((a.g.src i).snd (b.g.src i)).map
    (g i ⊓ ((a.g.src i).fst (b.g.src i)).comap (x i n)), fun s => ?_⟩
  dsimp only
  rw [f.map_via_graph, hf.src, hf.tgt]
  exact (Sheet.Map.UPLink.Arr.snd a.g b.g).map (hg.inf ((Sheet.Map.UPLink.Arr.fst a.g b.g).comap (hx s)))

end Plot

variable [L.FractionLaws] {v : ∀ i, (W i).Place} {w : V.Place} {h : ℝ}

/-- A local cut valued function of selectors descending from representatives. -/
def LocalPlot (p : L.Specializes v w) (hh : 0 ≤ h) (a : L.BLink)
    (X : (ι → ℕ) → V.C.Cut) : Prop :=
  ∃ x : ∀ i, ℕ → (W i).C.Cut, ∀ s, (p.toLines.red hh a).Cut (fun i => x i (s i)) (X s)

theorem Plot.spec {X : (ι → ℕ) → V.G.Cut} (hx : Plot a X)
    (p : L.Specializes v w) (hh : 0 ≤ h) :
    LocalPlot p hh a (fun s => w.spec h a.tgt (X s)) := by
  obtain ⟨x,hx⟩ := hx
  exact ⟨fun i n => (v i).spec h (a.src i) (x i n), fun s => p.spec hh a (hx s)⟩

namespace LocalPlot

variable {p : L.Specializes v w} {hh : 0 ≤ h} {X Y : (ι → ℕ) → V.C.Cut}

theorem le (hx : LocalPlot p hh a X) (s : ι → ℕ) : X s ≤ (w.red h a.tgt).full := by
  obtain ⟨x,hx⟩ := hx
  exact (hx s).le

variable [L.CutLaws]

theorem obs (hx : LocalPlot p hh a X) : Obs U (fun s => V.charge (X s)) := by
  obtain ⟨x,hx⟩ := hx
  exact ⟨fun i n => (W i).charge (x i n), fun s => CutLaws.charge (hx s)⟩

theorem inf (hx : LocalPlot p hh a X) (hy : LocalPlot p hh a Y) :
    LocalPlot p hh a (fun s => X s ⊓ Y s) := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  exact ⟨fun i n => x i n ⊓ y i n, fun s => CutLaws.inf (hx s) (hy s)⟩

theorem distribute [V.Strict] (hx : LocalPlot p hh a X) (hy : LocalPlot p hh a Y)
    (h : ∀ᶠ n in atTop, X (K n) ≤ Y (K n)) :
    ∀ᶠ s in df U, X s ≤ Y s :=
  transfer_le V.charge.loc
    (fun s => V.charge.loc.local_mono (w.tor_red hh _).strict (hx.le s))
    hx.obs (hx.inf hy).obs h

variable [L.ArrowLaws] [L.PlaceLaws] [∀ i, (W i).Strict] [V.Strict]

/-- Map through any fixed arrow (lift its graph and use lattice operations). -/
theorem map (hx : LocalPlot p hh a X) (b : L.BLink) {f : V.C.Arr}
    (hf : f :ₒ w.red h a.tgt ⟶ w.red h b.tgt) :
    LocalPlot p hh b (fun s => f.map (X s)) := by
  obtain ⟨x,hx⟩ := hx
  let A := p.toLines.red hh a
  let B := p.toLines.red hh b
  have same := p.toLines.red_plus hh a b
  obtain ⟨g,hg⟩ : ∃ g, (p.toLines.red hh (a.plus b)).Cut g f.graph := by
    apply PlaceLaws.red_surj
    change _ ≤ (p.toLines.red hh (a.plus b)).tgt.full
    rw [same.tgt]
    exact hf.graph_le_full
  refine ⟨fun i n => ((A.src i).snd (B.src i)).map
    (g i ⊓ ((A.src i).fst (B.src i)).comap (x i n)), fun s => ?_⟩
  dsimp only
  rw [f.map_via_graph, hf.src, hf.tgt]
  exact ArrowLaws.map (TLink.Arr.snd A B) (CutLaws.inf (hg.same same)
    (ArrowLaws.comap (TLink.Arr.fst A B) (hx s)))

end LocalPlot

end OAI.NumberTheory.BSD.RADCOM.Coh.IsoSatProof
