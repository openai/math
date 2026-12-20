module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Tasks
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.FullOps
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Reduction
import OAI.NumberTheory.BSD.RADCOM.Cat.SubMap
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.EpiKernel

/-!
# Quotient presentations respect operations
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology

section
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

variable [L.BundleLaws] [∀ i, (W i).Core] [V.Core]

open BLink.FullCut

private theorem ker_mul (x y : L.TLink) :
    (x.num * y.num).FullCut (fun i => (x.p i * y.p i).ker) (x.q * y.q).ker := by
  refine ((x.frac.ker.mul (full y.num)).sup ((full x.num).mul y.frac.ker)
    (x.frac.ker.mul y.frac.ker)
    (y.frac.ker.host.mono fun _ e => mul_le_mul_right e _)
    (x.frac.ker.host.mono fun _ e => mul_le_mul_left e _)).congr₂ ?_ ?_
  · filter_upwards [x.frac.host, y.frac.host] with i a b
    rw [a.2.2.ker_mul_rect b.2.2, a.2.1.src, b.2.1.src]
    rfl
  · rw [x.frac.epi.ker_mul_rect y.frac.epi, x.frac.on.src, y.frac.on.src]

private theorem sub {x : L.TLink} {F G} (h : x.Cut F G) :
    L.Fraction h.numerator
      (fun i => (x.src i).sub (F i)) (x.tgt.sub G)
      (fun i => (x.p i).subMap ((x.p i).comap (F i)) (F i))
      (x.q.subMap (x.q.comap G) G) where
  host := by
    filter_upwards [x.frac.host, h.host] with i a b
    exact ⟨a.1.sub _, a.2.1.subMap .., Arr.epi_subMap (a.2.2.map_comap (by rwa [a.2.1.tgt]))⟩
  tor := x.tor_tgt.sub _
  on := x.frac.on.subMap ..
  epi := Arr.epi_subMap (x.frac.epi.map_comap (x.frac.on.tgt.symm ▸ h.le))
  ker := by
    refine (x.frac.ker.comap_incl h.lift (.of_forall fun i => Arr.ker_le_comap ..)).congr₂ ?_ ?_
    · filter_upwards [x.frac.host, h.host] with i a b
      rw [Arr.ker_subMap (a.2.2.map_comap (a.2.1.tgt.symm ▸ b)).le, a.2.1.src]
    · rw [Arr.ker_subMap (x.frac.epi.map_comap (x.frac.on.tgt.symm ▸ h.le)).le, x.frac.on.src]

private theorem red {v w} (p : L.Lines v w) {h : ℝ} (hh : 0 ≤ h) (a : L.BLink) :
    L.Fraction a
      (fun i => (v i).red h (a.src i)) (w.red h a.tgt)
      (fun i => (v i).reduce h (a.src i)) (w.reduce h a.tgt) where
  host := .of_forall fun i => ⟨(v i).tor_red hh _, by wt, (v i).epi_reduce ..⟩
  tor := w.tor_red hh _
  on := by wt
  epi := w.epi_reduce ..
  ker := by
    refine (of_below (b := p.shift (-h) a) (a := a) (one_mul a.g)
      (a.bundle_src.mono fun i b => (v i).below_incoming hh b)).congr₂ ?_ ?_
    · filter_upwards [a.bundle_src] with i b
      rw [Place.ker_reduce, Place.power, (v i).incoming_eq_incl hh b]; rfl
    · rw [Place.ker_reduce, Place.power, w.incoming_eq_incl hh a.bundle_tgt]; rfl

private theorem fracs : L.FractionLaws where
  zero := {
    host := .of_forall fun i => ⟨(W i).tor_zero, ⟨rfl, rfl⟩, Ob.epi_id _⟩
    tor := V.tor_zero
    on := ⟨rfl, rfl⟩
    epi := Ob.epi_id _
    ker := (full 0).congr₂ (.of_forall fun i => by simp) (by simp)
  }
  plus x y := {
    host := (x.frac.host.and y.frac.host).mono fun _ ⟨⟨a, h, e⟩, b, k, d⟩ =>
      ⟨a.plus b, h.plus k, e.plus d⟩
    tor := x.tor_tgt.plus y.tor_tgt
    on := x.frac.on.plus y.frac.on
    epi := x.frac.epi.plus y.frac.epi
    ker := by
      refine (x.frac.ker.box y.frac.ker).congr₂ ?_ ?_
      · filter_upwards [x.frac.host, y.frac.host] with i a b
        rw [Arr.ker_plus, a.2.1.src, b.2.1.src]
      · rw [Arr.ker_plus, x.frac.on.src, y.frac.on.src]
  }
  mul x y := {
    host := (x.frac.host.and y.frac.host).mono fun _ ⟨⟨a, h, e⟩, _, k, d⟩ =>
      ⟨a.mul_right _, h.mul k, e.mul d⟩
    tor := x.tor_tgt.mul_right _
    on := x.frac.on.mul y.frac.on
    epi := x.frac.epi.mul y.frac.epi
    ker := ker_mul x y
  }
  mul_left a x := {
    host := x.frac.host.mono fun _ ⟨b, h, e⟩ =>
      ⟨b.mul_left _, Arr.On.mul ⟨rfl, rfl⟩ h, (Ob.epi_id _).mul e⟩
    tor := x.tor_tgt.mul_left _
    on := Arr.On.mul ⟨rfl, rfl⟩ x.frac.on
    epi := (Ob.epi_id _).mul x.frac.epi
    ker := ((full a).mul x.frac.ker).congr₂
      (x.frac.host.mono fun _ h => (h.2.2.ker_id_mul_rect _).symm)
      (x.frac.epi.ker_id_mul_rect _).symm
  }
  mul_right x a := {
    host := x.frac.host.mono fun _ ⟨b, h, e⟩ =>
      ⟨b.mul_right _, h.mul ⟨rfl, rfl⟩, e.mul (Ob.epi_id _)⟩
    tor := x.tor_tgt.mul_right _
    on := x.frac.on.mul ⟨rfl, rfl⟩
    epi := x.frac.epi.mul (Ob.epi_id _)
    ker := (x.frac.ker.mul (full a)).congr₂
      (x.frac.host.mono fun _ h => (h.2.2.ker_mul_id_rect _).symm)
      (x.frac.epi.ker_mul_id_rect _).symm
  }
  sub := Ultra.sub
  quot {x F G} h := {
    host := x.frac.host.mono fun _ ⟨a, h, e⟩ =>
      ⟨a.quot _, Arr.On.comp (by wt) h, (Ob.epi_proj ..).comp e (by wt)⟩
    tor := x.tor_tgt.quot _
    on := Arr.On.comp (by wt) x.frac.on
    epi := (Ob.epi_proj ..).comp x.frac.epi (by rw [x.frac.on.tgt]; wt)
    ker := by
      refine h.lift.congr₂ ?_ ?_
      · filter_upwards [x.frac.host, h.host] with i hi l
        rw [Arr.ker_comp (by rw [hi.2.1.tgt]; wt), Ob.ker_proj l]
      · rw [Arr.ker_comp (by rw [x.frac.on.tgt]; wt), Ob.ker_proj h.le]
  }
  red := Ultra.red

end

public theorem fractionTheory : FractionTheory := by
  intro _ _ _ _ _ _ _ _ _ _ _
  exact fracs

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
