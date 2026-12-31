module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Quiet
import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Range

/-!
# Automatic recordings for slow streams at any one vertex
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter Scale Amp
open scoped NNReal ENNReal Topology

namespace Concerto

variable {E : Point} {C : Concerto E Amp.w} {P : Tactus C}
variable {T : Zoom E} {I : ℕ → Type} [∀ n, Finite (I n)]
variable {x y : ℕ} {S : Finset ℕ} {η : ℝ}
variable {j k : ℕ → ℕ} {e : ℕ → C.Edge x y}


section
variable (C T I)

abbrev refrain (x : ℕ) :=
  fun n => ACloud.pi (fun _ : I n => C.tune x)

def lull (x : ℕ) : Submodule T.target.R (C.Song T I x) :=
  T.ice (C.refrain I x) 1

variable {T I}

/-- Song in the unit ice, in particular with compatible rows. -/
def Lull (u : C.Song T I x) : Prop := u ∈ C.lull T I x

end

namespace Track
variable (u : C.SongTrack T I x)

/-- Fixed-radius bound on rows of a song, as used in Evaluates. -/
def Calm (r : ℝ≥0) : Prop := ∀ᶠ s in roll T I, u s ∈ (C.tune x).ball r

theorem Calm.lull {u : C.SongTrack T I x} {r} (h : u.Calm r) : C.Lull u.val := by
  refine T.ice_mul_le (C.refrain I x) (vol_nonneg _) (vol_qp r) 1 ?_
  rw [mul_one]
  exact T.ice_of_floe _ ((u.floe (fun _ => C.tune x) _).mpr h)

theorem lull_radius (h : C.Lull u.val) :
    ∃ r : ℕ → ℝ≥0, QP (vol r) ∧
      ∀ᶠ s in roll T I, u s ∈ (C.tune x).ball (r s.n) := by
  obtain ⟨a,pos,qp,ok⟩ := (T.mem_ice (C.refrain I x)).mp h
  rw [mul_one] at ok
  obtain ⟨r,rfl⟩ := uf.cls_surjective a
  let v n := (r n).toNNReal
  have eq : vol v = uf.cls r :=
    uf.cls_eq.mpr (((uf.cls_le (fun _ => (0:ℝ)) _).mp pos.le).mono fun _ b =>
      Real.coe_toNNReal _ b)
  refine ⟨v,eq.symm ▸ qp, (u.floe (fun _ => C.tune x) v).mp ?_⟩
  rw [eq]
  exact ok

end Track

variable {u : C.Song T I x}

theorem Lull.step (h : C.Lull u) (le : j ≤ᶠ[uf.f] k) :
    C.stepDown x j k (C.readSong x k u) = C.readSong x j u :=
  (Track.raw u).step_read le <| by
    obtain ⟨_,_,b⟩ := (Track.raw u).lull_radius h
    exact b.mono fun _ q => (C.tune_ball.mp q).2

theorem Lull.low (h : C.Lull u) (k) :
    C.Low (W k) (C.readSong x k u) := by
  obtain ⟨r,qp,b⟩ := (Track.raw u).lull_radius h
  have hv := ((Track.raw u).read k).low (r := fun n => w (k n) * r n)
    (b.mono fun _ q => (C.tune_ball.mp q).1 _)
  rw [vol_mul,mul_comm] at hv
  exact T.ice_mul_le _ (vol_nonneg _) qp _ hv

theorem Lull.low_fine (h : C.Lull u) (k' : Fine k) :
    C.Low hush (C.readSong x k u) :=
  (h.low k).mono k'.W_le_hush

namespace Cascade
variable {F : Cascade C T I}
namespace Flowing

theorem listen (g : F.Flowing P) (h : C.Lull u) :
    ∃ q, F.Records u q := by
  refine g.knit (fun k => F.digit x k (C.readSong x k u)) ?_
  intro j k k' j' le
  rw [← g.digit_down k' j' le (h.low_fine k').relax,h.step le]

theorem exists_singer (g : F.Flowing P) (x) :
    ∃ f : C.lull T I x →ₗ[T.target.R] F.Thread x, ∀ u, F.Records u.val (f u) := by
  choose f a using fun u : C.lull T I x => g.listen u.prop
  have low (u : C.lull T I x) (k) (h : Fine k) :=
    ((show C.Lull u.val from u.prop).low_fine h).relax
  have sub (u v) : f (u-v) = f u - f v := by
    refine g.peek_ext fun k h => ?_
    rw [a (u-v) k h, map_sub, a u k h, a v k h, Submodule.coe_sub, map_sub]
    exact g.digit_sub h (low u k h) (low v k h)
  refine ⟨⟨(AddMonoidHom.ofMapSub f sub).toAddHom, fun r u => ?_⟩, a⟩
  change f (r • u) = r • f u
  refine g.peek_ext fun k h => ?_
  rw [a (r • u) k h,map_smul,a u k h,Submodule.coe_smul_of_tower,map_smul]
  exact g.digit_smul h (low u k h) r

def singer (g : F.Flowing P) (x) : C.lull T I x →ₗ[T.target.R] F.Thread x :=
  (g.exists_singer x).choose

theorem records_singer (g : F.Flowing P) (x) (u) :
    F.Records u.val (g.singer x u) :=
  (g.exists_singer x).choose_spec u

theorem records_zero (g : F.Flowing P) (x) :
    F.Records (0 : C.Song T I x) 0 := by
  intro k h
  rw [map_zero,map_zero,g.digit_zero _ h]

theorem accepts (g : F.Flowing P) (z : C.SignalTrack T I)
    (h : ∀ x, C.Lull (z.solo x).val) :
    ∃ q, F.Accepts z.val q := by
  choose q a using fun x => g.listen (h x)
  exact ⟨q,a⟩

end Flowing

omit [∀ n, Finite (I n)] in
/-- Edge law on its own, formulated with Tracks. -/
def Melody (F : Cascade C T I) (P : Tactus C) : Prop :=
  ∀ {x y} {e : ℕ → C.Edge x y} {k}, P.Drive e k →
  ∀ {r} (u : C.SongTrack T I x) (v : C.SongTrack T I y),
    u.Calm r → v.Calm r →
    (∀ᶠ s in roll T I, C.Horizontal (e s.n) (u s) (v s)) →
    ∀ {a : ∀ n, Finset (I n)}, POL' (fun n => ((a n).card : ℝ)) →
    Silent T a u.val → Silent T a v.val →
    F.Resonates e k (u.read k).val (v.read _).val

omit [∀ n, Finite (I n)] in
theorem Evaluates.melody (h : F.Evaluates P) : F.Melody P := by
  intro x y e k d r u v cu cv uv a s hu hv
  refine h.edge d (r := r) ?_ s hu hv
  exact (u.test₂ v (fun s l t => l ∈ (C.tune x).ball r ∧ t ∈ (C.tune y).ball r ∧
    C.Horizontal (e s.n) l t)).mpr (cu.and (cv.and uv))

theorem Melody.solves (h : F.Melody P) (p : P.Steady) (g : F.Flowing P)
    (η' : 0 < η) (z : C.SignalTrack T I) (sp : C.Sparse z.val) {r}
    (rows : ∀ᶠ s in roll T I, z s ∈ C.Ball S (P.tests η) r) :
    ∃ q, F.Lines S η q ∧ F.Accepts z.val q := by
  obtain ⟨a,size,sil⟩ := sp
  have silent (x) : Silent T a (z.solo x).val :=
    sil.map (Y := fun _ => C.Stream x) (fun _ => LinearMap.proj x)
  have calm (x) : (z.solo x).Calm r :=
    rows.mono fun _ b => C.stage_ball.mp b.1 x
  obtain ⟨q,reads⟩ := g.accepts z (fun x => (calm x).lull)
  have recd (x) : F.Records (z.solo x).val (q x) := reads.records x
  refine ⟨q,(g.lines η').mpr ⟨?_,?_⟩,reads⟩
  · intro x hx
    have zz := (z.solo x).val_zero (rows.mono fun _ b => b.2.1 x hx)
    exact g.records_unique (zz ▸ recd x) (g.records_zero x)
  · intro x hx y hy f ok
    exact (records_pair p (recd x) (recd y) f).mpr fun _ d =>
      h d _ _ (calm x) (calm y)
        (rows.mono fun _ b => b.2.2 x hx y hy f ok) size (silent x) (silent y)

theorem Melody.evaluates (h : F.Melody P) (p : P.Steady) (g : F.Flowing P) :
    F.Evaluates P where
  edge {x y e _} d {r u v} ok := by
    change ∀ᶠ s in roll T I, (Track.raw u) s ∈ (C.tune x).ball r ∧
      (Track.raw v) s ∈ (C.tune y).ball r ∧
      C.Horizontal (e s.n) ((Track.raw u) s) ((Track.raw v) s) at ok
    exact h d (Track.raw u) (Track.raw v)
      (ok.mono fun _ b => b.1) (ok.mono fun _ b => b.2.1) (ok.mono fun _ b => b.2.2)
  solve {_ _ _} η' {z} sp rows :=
    h.solves p g η' (Track.raw z) sp rows
