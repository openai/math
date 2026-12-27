module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Remainder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Readout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.Rack

/-! # Unary CRT stencils

Secondary centers distinct in residue, with nonnegative reading depths.
There is a canonical interpolation endomorphism matching prescribed readings.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Jump
open SharedCat Common.Hodge Marker

variable {p : Nat.Primes}

open FM

/-- Distinct residues for secondary centers. -/
def Apart (a b : Center p) := ∀ n, ‖a.val n - b.val n‖ = 1

lemma Apart.symm {a b : Center p} (h : Apart a b) : Apart b a :=
  fun _ => (norm_sub_rev ..).trans (h _)

lemma apart_zero_one : Apart (p := p) 0 1 := by simp [Apart]

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
    (W : Window p C)
    {ι : Type} [Fintype ι]

namespace Window

variable (t : Track) {f : El W.room}

lemma crt_same (c : ι → Center p) (hc : Pairwise fun i j => Apart (c i) (c j))
    {r : ℝ} (hr : 0 ≤ r) (hA : Fintype.card ι * r ≤ t.A)
    (hf : f ∈ (W.pad t).deg (Fintype.card ι * r))
    (hv : ∀ i, f ∈ (W.pad t).van (c i).val r) :
    f = 0 :=
  W.pad_crt t (fun i => (c i).val) (fun _ => r)
    (fun i n => (c i).norm n) hc (fun _ => hr) (by simpa) (by simpa) hv


lemma crt_pair {a b : Center p} (hab : Apart a b)
    {u v} (hu : 0 ≤ u) (hv : 0 ≤ v) (hA : u+v ≤ t.A)
    (hf : f ∈ (W.pad t).deg (u+v))
    (ha : f ∈ (W.pad t).van a.val u) (hb : f ∈ (W.pad t).van b.val v) :
    f = 0 :=
  W.pad_crt t (xy b.val a.val) (xy v u)
    (fun | false => b.norm | true => a.norm)
    (fun | false, true, _ => hab.symm | true, false, _ => hab)
    (fun | false => hv | true => hu)
    (by simpa) (by simpa) (fun | false => hb | true => ha)

lemma crt_two {a b : Center p} (hab : Apart a b)
    {u v} (hf : f ∈ (W.pad t).deg (u+v))
    (ha : f ∈ (W.pad t).van a.val u) (hb : f ∈ (W.pad t).van b.val v) :
    f = 0 := by
  let k := W.pad t
  rcases le_total u 0 with hu|hu
  · exact k.detect (mem_of_le (k.deg_mono (by linarith : u+v ≤ v)) hf) hb
  rcases le_total v 0 with hv|hv
  · exact k.detect (mem_of_le (k.deg_mono (by linarith : u+v ≤ u)) hf) ha
  rcases le_total (u+v) t.A with h|h
  · exact W.crt_pair t hab hu hv h hf ha hb
  rcases le_total t.A u with h'|h'
  · exact k.detect (by rw [k.deg_top h']; exact mem_top _) ha
  exact W.crt_pair t hab hu (sub_nonneg.mpr h') (by linarith)
    (by rw [show u+(t.A-u) = t.A by ring,k.deg_top]; exact mem_top _; exact le_rfl)
    ha (mem_of_le (k.van_anti _ (by linarith)) hb)

end Window

structure Stencil (p : Nat.Primes) (ι : Type) where
  c : ι → Center p
  depth : ℝ
  label : ι → ℤ

namespace Stencil

variable (s : Stencil p ι)

def width := Fintype.card ι * s.depth

structure Ready (t : Track) : Prop where
  apart : Pairwise fun i j => Apart (s.c i) (s.c j)
  nonneg : 0 ≤ s.depth
  bound : s.width ≤ t.A

variable (t : Track)

def readout : Readout ι W.room where
  source := (W.pad t).deg s.width
  read i := (W.pad t).tay (s.c i).val s.depth

def interp : End W.room :=
  (s.readout W t).solve (fun i => (s.readout W t).read i * (s.label i))

def Matches (f g : El W.room) :=
  g ∈ (W.pad t).deg s.width ∧
  ∀ i, g - s.label i • f ∈ (W.pad t).van (s.c i).val s.depth



namespace Ready

variable {s t} (h : s.Ready t)
include h

lemma detect : (s.readout W t).Detect :=
  fun _ hf he => W.crt_same t s.c h.apart h.nonneg h.bound hf
    (fun i => (W.pad t).mem_van.mpr (he i))

lemma width_nonneg : 0 ≤ s.width := mul_nonneg (by positivity) h.nonneg

lemma matches_interp (f) : s.Matches W t f (s.interp W t ❯ f) := by
  have hsize : size ((W.pad t).deg s.width) = ∑ _i : ι, size ((W.pad t).deg s.depth) := by
    rw [(W.pad_sized t).deg, (Pitch.ofOri t.ori).clip_eq h.width_nonneg h.bound]
    by_cases hn : Nonempty ι
    · have hd : s.depth ≤ s.width :=
        le_mul_of_one_le_left h.nonneg (by exact_mod_cast Fintype.card_pos (α := ι))
      rw [Finset.sum_const,nsmul_eq_mul, Finset.card_univ, (W.pad_sized t).deg,
        (Pitch.ofOri t.ori).clip_eq h.nonneg (hd.trans h.bound)]
      unfold width; ring
    · have := not_nonempty_iff.mp hn
      simp [width]
  have hfits : (s.readout W t).Fits (fun _ => (W.pad t).deg s.depth) :=
    (s.readout W t).fits (h.detect W) (fun _ _ _ => (W.pad t).apply_tay ..) hsize
  obtain ⟨hf,he⟩ := hfits.solve_spec
    (fun i => (s.readout W t).read i * (s.label i))
    (fun x i => by rw [mul_act]; exact (W.pad t).apply_tay ..) f
  refine ⟨hf,fun i => ?_⟩
  rw [Console.mem_van,map_sub,sub_eq_zero]
  simpa only [mul_act,intCast_act] using! he i


lemma interp_deg (f) : s.interp W t ❯ f ∈ (W.pad t).deg s.width :=
  (h.matches_interp W f).1

lemma interp_van (f i) :
    s.interp W t ❯ f - s.label i • f ∈ (W.pad t).van (s.c i).val s.depth :=
  (h.matches_interp W f).2 i

lemma interp_unique {f g} (hg : s.Matches W t f g) : s.interp W t ❯ f = g := by
  apply sub_eq_zero.mp
  refine W.crt_same t _ h.apart h.nonneg h.bound
    (Subobject.sub_mem _ (h.interp_deg W f) hg.1) (fun i => ?_)
  simpa using Subobject.sub_mem _ (h.interp_van W f i) (hg.2 i)

lemma links {W' : Window p C} {z : W.room ⟶ W'.room}
    (hz : (W.pad t).Matches (W'.pad t) z) :
    Links z (s.interp W t) (s.interp W' t) := by
  intro f
  refine (h.interp_unique W' ⟨hz.deg (h.interp_deg W f), fun i => ?_⟩).symm
  simpa only [map_sub,map_zsmul] using hz.van (h.interp_van W f i)

lemma comm {z} (hz : (W.pad t).Central z) :
    Commute z (s.interp W t) :=
  links_comm.mp (h.links W hz.matches)

lemma central {u : Track} (ne : t.key ≠ u.key) :
    (W.pad u).Central (s.interp W t) :=
  fun _ ha => (h.comm W (W.pad_separate ne.symm ha)).symm

end Ready
end Stencil


namespace Window

variable (t : Track) (R : Rod p) (d : ℝ)

/-- Unary rod remainder. -/
def res : End W.room := project ((W.pad t).deg d) (W.order t R d) 1

lemma res_spec (f) :
    W.res t R d ❯ f ∈ (W.pad t).deg d ∧
    f - W.res t R d ❯ f ∈ W.order t R d := by
  have hd := (W.order_blade t R d).disjoint
  have hs := (W.order_blade t R d).split
  change Disjoint (_ ⊓ ⊤) (_ ⊓ ⊤) at hd
  change ⊤ = (_ ⊓ ⊤) ⊔ (_ ⊓ ⊤) at hs
  rw [inf_top_eq, inf_top_eq] at hd hs
  simpa only [res,one_act] using project_spec _ _ 1 hd (fun _ => by rw [← hs]; exact mem_top _) f

lemma res_unique {f g} (hg : g ∈ (W.pad t).deg d) (he : f - g ∈ W.order t R d) :
    W.res t R d ❯ f = g := by
  obtain ⟨ha,hb⟩ := W.res_spec t R d f
  exact (W.order_blade t R d).unique (mem_top _) (mem_top _) ha hg
    (by simpa using Subobject.sub_mem _ he hb)

lemma res_zero (f) : W.res t R d ❯ f = 0 ↔ f ∈ W.order t R d :=
  ⟨fun hz => by simpa [hz] using (W.res_spec t R d f).2,
   fun hf => W.res_unique t R d (by simp) (by simpa)⟩


lemma res_central {u : Track} (ne : t.key ≠ u.key) : (W.pad u).Central (W.res t R d) := by
  intro a ha
  refine commute_iff_act.mpr fun f => ?_
  obtain ⟨hf,hg⟩ := W.res_spec t R d f
  refine W.res_unique t R d ((W.pad_separate ne.symm ha).deg hf) ?_
  rw [← map_sub]
  exact (W.order_stable t R ne.symm d).mem ha hg

lemma preserves_order {a} (h : Commute a (W.res t R d)) :
    Pres a (W.order t R d) := by
  intro f hf
  rw [← W.res_zero] at hf ⊢
  rw [h.symm.acts,hf,map_zero]

end Window

lemma Stencil.Ready.order {s : Stencil p ι} {t u} (h : s.Ready t) (ne : t.key ≠ u.key) (R d) :
    Pres (s.interp W t) (W.order u R d) :=
  W.preserves_order u R d (h.comm W (W.res_central u R d ne.symm)).symm

end BSD.P3.Jump

end OAI.NumberTheory.BirchSwinnertonDyer
