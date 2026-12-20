module

public import OAI.NumberTheory.BSD.C09.Quaternion.MulRight
public import OAI.NumberTheory.BSD.C10.Outer.Spool
public import OAI.NumberTheory.BSD.C10.Scan.Tens
public import OAI.NumberTheory.BSD.C10.Scan.Pick

/-!
# Scans

A scan prepares queries of both facets at specified probes on site molds.
Each resulting mask is indexed by outer and inner index (in the vertical
case independent of inner index). We then speak of a `run` of a scan at
any finite power of sites, with independent choices of facets, probes
and compact sequences of translations.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Filter
open scoped Quaternion Topology

namespace OAI.NumberTheory.BSD.C10

variable {G : PhaseGroup} {ι : Type}

structure Scan (D : Deck G) (X : ι → D.A.N.Obj) where
  raw (f : Facet) (x : ℍ) (i : ι) (j : ℕ) : Mold D (X i)

namespace Scan

variable {D : Deck G} {X : ι → D.A.N.Obj} (s : Scan D X)

/-- Single site query. -/
def one (c : Pick G ι) (i : ι) (j : ℕ) : Mold D (X i) :=
  (s.raw c.mode c.x i j).tr (c.z i)

variable {I : Type} [Fintype I]

/-- Queries on a finite power of sites. -/
def many (c : I → Pick G ι) (i : ι) (j : ℕ) :
    Mold D (Obj.tensor (fun _ : I => X i)) :=
  Mold.tensor fun k => s.one (c k) i j

/-- Query on a power of sites with external factor. -/
def run (c : I → Pick G ι) (Y : D.A.N.Obj) (i : ι) (j : ℕ) :
    Mold D (Obj.tensor (fun _ : I => X i) ⊗ₒ Y) :=
  (s.many c i j).cyl Y

/-- Basic single-site properties. -/
structure Seed (u : Ultrafilter ι) : Prop where
  vol : Tendsto (fun i => (X i).vol) u (𝓝 1)
  good (f x i j) : (s.raw f x i j).Good
  zero (f i j) : s.raw f 0 i j = Mold.blank D (X i)
  ver (x i j) : s.raw .ver x i j = s.raw .ver x i 0
  hor (x i) : Tendsto (fun j => len (s.raw .hor x i j).cut) free (𝓝 (X i).vol)
  mom (f x) : Tendsto (fun p => (s.raw f x p.1 p.2).mom) (plusJ u).toFilter (𝓝 0)
  tendsto_len (f x) : Tendsto (fun p => len (s.raw f x p.1 p.2).cut) (plusJ u).toFilter (𝓝 1)

/-- Basic scan properties (includes the power lemmas). -/
structure Basic (u : Ultrafilter ι) : Prop extends s.Seed u where
  good_many {I : Type} [Fintype I] (c : I → Pick G ι) (i j) : (s.many c i j).Good
  zero_many {I : Type} [Fintype I] (c : I → Pick G ι) (hc : ∀ k, (c k).x = 0)
    (i j) : s.many c i j = Mold.blank D _
  tr_many {I : Type} [Fintype I] (c : I → Pick G ι) (z : ZSeq ι G) (i j) :
    (s.many c i j).tr (z i) = s.many (fun k => (c k).tr z) i j
  hor_many {I : Type} [Fintype I] (c : I → Pick G ι) (hc : ∀ k, (c k).mode = .hor) (i) :
    Tendsto (fun j => len (s.many c i j).cut)
      free (𝓝 (Obj.tensor (fun _ : I => X i)).vol)
  mom_many {I : Type} [Fintype I] (c : I → Pick G ι) :
    Tendsto (fun p => (s.many c p.1 p.2).mom) (plusJ u).toFilter (𝓝 0)
  len_many {I : Type} [Fintype I] (c : I → Pick G ι) :
    Tendsto (fun p => len (s.many c p.1 p.2).cut) (plusJ u).toFilter (𝓝 1)

namespace Seed

variable {s} {u : Ultrafilter ι} (h : s.Seed u)
include h

section One
variable (c : Pick G ι)

theorem plain_one (f x i j) : s.one (Pick.plain f x) i j = s.raw f x i j :=
  (h.good _ _ _ _).tr_one

theorem good_one (i j) : (s.one c i j).Good := (h.good _ _ _ _).tr _

theorem zero_one (hc : c.x = 0) (i j) : s.one c i j = Mold.blank D _ := by
  rw [one, hc, h.zero, Mold.tr_blank]

theorem ver_one (hc : c.mode = .ver) (i j) : s.one c i j = s.one c i 0 := by
  rw [one, one, hc, h.ver]

theorem tr_one (z : ZSeq ι G) (i j) :
    (s.one c i j).tr (z i) = s.one (c.tr z) i j :=
  (h.good _ _ _ _).tr_tr ..

theorem hor_one (hc : c.mode = .hor) (i) :
    Tendsto (fun j => len (s.one c i j).cut) free (𝓝 (X i).vol) := by
  simp_rw [one, (h.good _ _ _ _).len_tr, hc]
  exact h.hor _ _

theorem len_one :
    Tendsto (fun p => len (s.one c p.1 p.2).cut) (plusJ u).toFilter (𝓝 1) := by
  simp_rw [one, (h.good _ _ _ _).len_tr]
  exact h.tendsto_len ..

theorem mom_one :
    Tendsto (fun p => (s.one c p.1 p.2).mom) (plusJ u).toFilter (𝓝 0) := by
  simp_rw [one, (h.good _ _ _ _).mom_tr]
  have ht : Tendsto (fun p => Z.freq (c.z p.1)) (plusJ u).toFilter (𝓝 (c.z.lim u).freq) :=
    tendsto_plusJ_of_selections fun _ =>
      Z.continuous_freq.continuousAt.tendsto.comp (c.z.tendsto_lim u)
  simpa using ht.mul (h.mom c.mode c.x)

end One

end Seed

namespace Basic

variable {s} {u : Ultrafilter ι} (h : s.Basic u) (c : I → Pick G ι)
include h

theorem ver_many (hc : ∀ k, (c k).mode = .ver) (i j) : s.many c i j = s.many c i 0 :=
  congrArg Mold.tensor (funext fun k => h.ver_one _ (hc k) i j)

theorem good_run (Y i j) : (s.run c Y i j).Good :=
  (h.good_many ..).cyl Y

theorem zero_run (Y) (hc : ∀ k, (c k).x = 0) (i j) :
    s.run c Y i j = Mold.blank D _ := by
  rw [run, h.zero_many c hc, Mold.blank_cyl]

theorem ver_run (Y) (hc : ∀ k, (c k).mode = .ver) (i j) :
    s.run c Y i j = s.run c Y i 0 := by
  rw [run, run, h.ver_many c hc]

theorem tr_run (Y) (z : ZSeq ι G) (i j) :
    (s.run c Y i j).tr (z i) = s.run (fun k => (c k).tr z) Y i j := by
  rw [run, run, (h.good_many ..).tr_cyl, h.tr_many]

theorem hor_run (Y) (hc : ∀ k, (c k).mode = .hor) (i) :
    Tendsto (fun j => len (s.run c Y i j).cut) free
      (𝓝 (Obj.tensor (fun _ : I => X i) ⊗ₒ Y).vol) := by
  simp_rw [run, Mold.len_cyl, TensorVol.vol_tens]
  exact (h.hor_many c hc i).mul_const _

variable {Y : ι → D.A.N.Obj} {v : ℝ} (hY : Tendsto (fun i => (Y i).vol) u (𝓝 v))
include hY

theorem len_run : Tendsto (fun p => len (s.run c (Y p.1) p.1 p.2).cut) (plusJ u).toFilter (𝓝 v) := by
  simp_rw [run, Mold.len_cyl]
  have ht : Tendsto (fun p => (Y p.1).vol) (plusJ u).toFilter (𝓝 v) :=
    tendsto_plusJ_of_selections fun _ => hY
  simpa using (h.len_many c).mul ht

theorem mom_run [Mold.Laws] :
    Tendsto (fun p => (s.run c (Y p.1) p.1 p.2).mom) (plusJ u).toFilter (𝓝 0) := by
  simp_rw [run, Mold.mom_cyl _ (h.good_many ..).good]
  have ht : Tendsto (fun p => (Y p.1).vol) (plusJ u).toFilter (𝓝 v) :=
    tendsto_plusJ_of_selections fun _ => hY
  simpa using (h.mom_many c).mul ht

end Basic

end Scan

section
variable {I : Type}

def probes (c : I → Pick G ι) (u : Ultrafilter ι) : QCol I :=
  Matrix.of fun k _ => (c k).probe u

def plains (f : Facet) (x : QCol I) : I → Pick G ι :=
  fun k => Pick.plain f (x k ())

@[simp] theorem probes_apply (c : I → Pick G ι) (u : Ultrafilter ι) (k : I) (i) :
    probes c u k i = (c k).probe u := rfl

@[simp] theorem probes_plains (f : Facet) (x : QCol I) (u : Ultrafilter ι) :
    probes (plains (G := G) f x) u = x := by ext : 1; simp [plains]

theorem probes_tr (c : I → Pick G ι) (z : ZSeq ι G) (u : Ultrafilter ι) :
    probes (fun k => (c k).tr z) u = (probes c u).mulRight (z.lim u).mark := by
  ext : 1; simp

theorem tendsto_probes (c : I → Pick G ι) (u : Ultrafilter ι) :
    Tendsto (fun i => QCol.ofFun fun k => (c k).actual i) u (𝓝 (probes c u)) :=
  tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun _ => (c k).tendsto u

end

variable {D : Deck G} {L M : Stage} [L.Tensor] [M.Tensor]
  {P : Carrier L M} {T : Transport (fun _ : Ind => D.A.N) L}
  {U : Transport (fun _ : ι => D.A.N) M} {forget : ι → Ind}

/-- Run at a cube with a spooled external factor. -/
abbrev Scan.word (S : Spool forget T P U) (σ : Scan D S.piece)
    {I : Idx} (c : I → Pick G ι) (E : T.External) (i : ι) (j : ℕ) :
    Mold D (S.raw I E i) :=
  σ.run c (E.fin (forget i)) i j

end OAI.NumberTheory.BSD.C10
