module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Deposit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Mesh.Comb

@[expose] public section
noncomputable section

/-!
# One tile of a patch

Compose residual with output comb path. If live, candidate input modes
from the residual calculation are consistent with this patch's fuzzy
means. Thus frequencies are recovered by the path to good precision.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

/-- Output mesh specification. -/
structure Comb (T : ℝ) where
  pos : 0 < T
  grid : Mesh (Span.full T pos.le)
  fine (i) : (grid.cell i).width ≤ 1/T
  axes : List Auxiliary
  mem (j : Auxiliary) : j ∈ axes
  length : axes.length = 6

namespace Comb

variable {T h : ℝ} (C : Comb T)

def deck := C.grid.deck C.axes

def frac (p : Patch h T) (d : C.deck) :=
  p.nominal (C.grid.mark C.axes d)

variable {R : Type} [CommRing R] [Spectra R]

def lens (p : Patch h T) (d : C.deck) (δ : ℝ) : R →+ R :=
  C.grid.op p.line δ C.axes d

lemma lens_stroke (p : Patch h T) (d δ) :
    Stroke Set.univ (C.lens (R := R) p d δ) :=
  C.grid.stroke _ _ _ _

variable (k : Knob)

def tile (p : Patch k.h T) (d : C.deck) (I : Band) (c : Cue) : Tri R :=
  ((C.lens p d c.2).comp (listen I)).toIntLinearMap.compMultilinearMap
    (k.residual I c)

lemma tile_eval (p : Patch k.h T) (d I c) (v : Triple R) :
    C.tile k p d I c v = C.lens p d c.2 (listen I (k.residual I c v)) := rfl

lemma tile_color (p : Patch k.h T) (d I c) :
    Colored (C.tile (R := R) k p d I c) := by
  intro g w v hyp
  rw [C.tile_eval]
  exact (C.lens_stroke ..).on_ink ((g _).listen (k.colored I c g _ _ hyp) _)

lemma tile_sum (p : Patch k.h T) (I c) (v : Triple R) :
    ∑ d, C.tile k p d I c v = listen I (k.residual I c v) :=
  C.grid.sum p.line c.2 _ _

open Spectral

variable [Spectral R] {v : Triple R} {z : Tone} {u : Triple Tone}

private lemma slope (p : Patch h T) (w : Witness p.chart v z u)
    (vi : ∀ i, p.Inside i (v i)) (f : Frac) (ef : ∀ i, f i * z.r = (u i).r) (j) :
    ∃ s : ℝ, z.s (p.line j) = s ∧
      f.mean (fun i => (p.cell j i).a) * z.r ≤ s ∧
      s ≤ f.mean (fun i => (p.cell j i).b) * z.r := by
  choose s e a b using fun i => (vi i j).real (w.live i) (p.mem j)
  refine ⟨_, w.s_eq _ (p.mem j) s e, ?_, ?_⟩
  · rw [Frac.mean,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by rw [mul_assoc,ef]; exact a i
  · rw [Frac.mean,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by rw [mul_assoc,ef]; exact b i

private lemma recovered (p : Patch h T) (w : Witness p.chart v z u)
    (vi : ∀ i, p.Inside i (v i)) (f : Frac) (ef : ∀ i, f i * z.r = (u i).r)
    {x : R} {d δ}
    (hx : Live p.chart (C.lens p d δ x) z)
    (hz : 0 < z.r) (hd : 0 < δ) (tiny : δ ≤ (1/T)*z.r) (i) :
    |f i - C.frac p d i| ≤ h := by
  refine p.nominal_close ?_ i
  intro j
  obtain ⟨s,es,a,b⟩ := slope p w vi f ef j
  have lo : -T * z.r ≤ s :=
    (mul_le_mul_of_nonneg_right
      ((f.mean_const (-T)).symm.le.trans (f.mean_mono (fun i => (p.bound j i).1))) hz.le).trans a
  have hi : s ≤ T * z.r :=
    b.trans (mul_le_mul_of_nonneg_right
      ((f.mean_mono (fun i => (p.bound j i).2)).trans (f.mean_const T).le) hz.le)
  obtain ⟨cellA,cellB⟩ := C.grid.bounds p.mem hx hd (C.mem j) C.fine es lo hi
  have eq : 2/T = 1/T + 1/T := by ring
  constructor
  · rw [eq]
    exact le_of_mul_le_mul_right (by linarith only [a,cellB,tiny]) hz
  · exact (le_of_mul_le_mul_right (cellA.trans b) hz).trans
      (le_add_of_nonneg_right (div_nonneg (by norm_num) C.pos.le))

private lemma near (p : Patch h T) (w : Witness p.chart v z u)
    (vi : ∀ i, p.Inside i (v i)) {x : R} {d δ}
    (hx : Live p.chart (C.lens p d δ x) z)
    {I : Band} (hi : Thin h I) (hr : z.r ∈ Set.Icc I.a I.b)
    (hd : 0 < δ) (tiny : δ ≤ (1/T)*z.r) (i) :
    NearFrac h I (C.frac p d i) (u i).r := by
  have hz := I.pos.trans_le hr.1
  let f : Frac := {
    val := fun i => (u i).r / z.r
    nn := fun i => div_nonneg (live_nonneg (w.live i)) hz.le
    sum := by
      rw [← Finset.sum_div,← w.r_eq,div_self hz.ne'] }
  have ef (j) : f j * z.r = (u j).r := div_mul_cancel₀ _ hz.ne'
  obtain ⟨a,b⟩ := abs_le.mp (C.recovered p w vi f ef hx hz hd tiny i)
  have g : 0 ≤ h := by linarith
  rw [← ef]
  constructor
  · exact (mul_le_mul_of_nonneg_right (by linarith : C.frac p d i - 2*h ≤ f i)
      I.pos.le).trans (mul_le_mul_of_nonneg_left hr.1 (f.nn i))
  · calc
      _ ≤ f i*((1+h)*I.a) := mul_le_mul_of_nonneg_left (hr.2.trans hi) (f.nn i)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (by linarith [mul_le_mul_of_nonneg_right (f.le_one i) g]) I.pos.le

lemma tile_fires (p : Patch k.h T)
    (vi : ∀ i, p.Inside i (v i)) {d I} {c : Cue}
    (hi : Thin k.h I) (hc : c.2 ∈ Set.Ioo 0 ((1/T)*I.a))
    (nz : C.tile k p d I c v ≠ 0) :
    k.Allowed (C.frac p d) ∧
      ∀ i, ∃ z, Live ∅ (v i) z ∧ NearFrac k.h I (C.frac p d i) z.r := by
  rw [C.tile_eval, ← (C.lens_stroke ..).listen_comm] at nz
  obtain ⟨w,lw,hr⟩ := listen_live p.compat nz
  have tiny : c.2 ≤ (1/T)*w.r := hc.2.le.trans
    (mul_le_mul_of_nonneg_left hr.1 (one_div_nonneg.mpr C.pos.le))
  have live := C.grid.live p.mem lw
  constructor
  · intro i
    obtain ⟨a,wa,r⟩ := k.residual_live p.free live i
    have n := C.near p wa vi lw hi hr hc.1 tiny
    rcases r with r | ⟨j,ne,r⟩
    · have t : C.frac p d i - 2*k.h ≤ k.t + 10*k.h :=
        le_of_mul_le_mul_right ((n i).1.trans r) I.pos
      exact .inl (by linarith [k.pos])
    · have t : k.t - 10*k.h ≤ C.frac p d j + 2*k.h :=
        le_of_mul_le_mul_right (r.trans (n j).2) I.pos
      exact .inr ⟨j,ne,by linarith [k.pos]⟩
  · intro i
    obtain ⟨a,wa,-⟩ := k.residual_live p.free live i
    exact ⟨a i, live_restrict (Set.empty_subset _) (wa.live i),
      C.near p wa vi lw hi hr hc.1 tiny i⟩

open Fan Filter Topology

/-- Output of filling one tile on one triple. -/
def Filled (p : Patch k.h T) (d : C.deck) (v : Triple R) (y : R) :=
  ∀ I, Thin k.h I → ∀ᶠ c in cues,
    listen I y = C.tile k p d I c v

variable {W : Type} [CommRing W] {α ι : Type} [Fintype α] [Fintype ι]

theorem assemble (p : ι → Patch k.h T) (out : (ι × C.deck) → Triple α → W)
    {x : α → W} {s : ι → Scene W α} {u}
    (sc : Scatter u (Scene.mk Set.univ (fun _ => x)) s)
    (fit : ∀ i, FitsPatch (s i) (p i))
    {t : Test W} (ht : t ∈ u)
    (fill : ∀ (d : ι × C.deck) q, C.Filled k (p d.1) d.2 ((s d.1).vec t q) (t (out d q))) :
    (Hoard.mk (Deck.of (ι × C.deck)) (fun d : ι × C.deck => C.frac (p d.1) d.2) out).Valid
      k x t := by
  intro I hi
  have hc : ∀ᶠ c in cues, c.2 ∈ Set.Ioo 0 ((1/T)*I.a) :=
    cues_small (Ioo_mem_nhdsGT (mul_pos (one_div_pos.mpr C.pos) I.pos))
  obtain ⟨c,cc,e⟩ := (hc.and (eventually_all.mpr fun d =>
    eventually_all.mpr fun q => fill d q I hi)).exists
  have h : t ∈ (Scene.mk Set.univ (fun _ => x)).tests ∩ u := ⟨Set.mem_univ _,ht⟩
  change Nonempty (Law k I (fun a => t (x a))
    (fun d : ι × C.deck => C.frac (p d.1) d.2) (fun d q => t (out d q)))
  refine ⟨{
    cue := c
    part := fun d i a => t ((s d.1).data i a)
    proj := fun d => sc.proj t h d.1
    form := fun d => C.tile k (p d.1) d.2 I c
    color := fun _ => C.tile_color k _ _ I c
    pay := e
    sum := ?_
    fires := fun d q v cut nz =>
      C.tile_fires k _ (fun i =>
        (fit d.1 t (sc.tests d.1 h) i (q i)).of_live (cut i)) hi cc nz
    }⟩
  intro ops q
  rw [Fintype.sum_prod_type]
  simp only [C.tile_sum, ← map_sum]
  exact congrArg (listen I) (sc.sum t h
    ((k.residual I c).compLinearMap (fun i => (ops i).toIntLinearMap)) q)

end Comb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
