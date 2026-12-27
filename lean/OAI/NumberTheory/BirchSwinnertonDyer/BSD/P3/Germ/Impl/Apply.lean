module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl.Column
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.ArcCat.Nuclear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.JImpl.Mean
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.NSeries.Entire


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl

open _root_.CategoryTheory CategoryTheory Filter Real
open Vol Vol.Ban Probe
open scoped ENNReal Topology

variable {S : Probe} [S.Saturated] {X Y : Ban ℂ S}

open MeasureTheory TopologicalSpace ArcCat Jensen Potential PV SharedCat
variable {U : Opens ℂ} {A : ArcCat U S} {f : A ⟶ A} {d : ℂ → EReal}
  {w : Measure ℂ}

/-- Local nuclear pivot not identically singular on any component;
inputs include its Riesz measure. -/
structure Square (f : A ⟶ A) (d : ℂ → EReal) (w : Measure ℂ) : Prop where
  nuclear : NColumn (f - 𝟙 _)
  mass : Potential.Local.Riesz d U w
  logs : ∀ z (hz : z ∈ U), Det.D ((ArcCat.eval z hz).map f) = d z

namespace Square

variable (a : Square f d w)
include a

lemma column : Column f := by
  simpa using a.nuclear.column.add (column_id _)

lemma reg_iff (e : X ≅ A.base) {P : Idx} (hp : P.disk.set ⊆ U) :
    Reg (pre e.hom f) P ↔ d P.disk.c ≠ ⊥ := by
  rw [← a.logs _ (hp P.disk.center_mem),Det.D_ne_bot_iff]
  have v : value (pre e.hom f) P.disk.c =
      e.hom ≫ (eval _ (hp P.disk.center_mem)).map f := by
    rw [value_mem,pre,Functor.map_comp,eval_const]
  refine ⟨fun r => ?_, fun h => ⟨⟨hp,pre_column a.column _⟩,by rw [v]; infer_instance⟩⟩
  have k := r.val_iso
  rw [v] at k
  exact IsIso.of_isIso_comp_left e.hom _

omit a in
lemma fee_liftCost (e : X ≅ A.base) {P : Idx} (r : Reg (pre e.hom f) P) (n : ℕ) :
    Det.liftCost (mapPi (fun _ => e.hom) ≫
        (jet n).map ((expands _ r.subset).map f)) = r.fee n := by
  have eq : jetCol P (pre e.hom f) n =
      mapPi (fun _ => e.hom) ≫ (jet n).map ((expands _ r.subset).map f) := by
    rw [jetCol,r.guard.expansion,Functor.map_comp, expands_const,Functor.map_comp, jet_const]
  rw [← eq]
  have := r.iso n
  funext t
  exact Det.liftCost_iso _ _

lemma iter (e : X ≅ A.base) {P : Idx} (r : Reg (pre e.hom f) P) :
    r.At (increment d P.disk.c P.disk.r) := by
  have hc := (a.reg_iff e r.subset).mp r
  obtain ⟨_,b⟩ := JImpl.Local.exists_formula a.nuclear a.logs P.disk r.subset P.pos hc
  have h := (b.law e.hom).bounds
  simp only [JImpl.price, fee_liftCost e r] at h
  refine ⟨a.mass.increment_nonneg hc P.pos r.subset, ?_, h.2⟩
  intro t ht
  obtain ⟨u,hu⟩ := h.1 t ht
  exact ⟨max 0 u,le_max_left ..,fun n =>
    le_trans (ocost_mono _ (le_max_right ..)) (hu n)⟩

def toFine (a : Square f d w) (e : X ≅ A.base) (hr : Ready (pre e.hom f)) :
    Fine (pre e.hom f) where
  toReady := hr
  d := d
  w := w
  mass := a.mass
  reg_iff := a.reg_iff e
  iter := a.iter e

lemma exists_lens :
    ∃ m : Lens f, m.fine.d = d ∧ m.fine.w = w := by
  obtain ⟨X,e,-,hr⟩ := smaller_source a.column
  exact ⟨⟨_,(ArcCat.const U).mapIso e,a.toFine e hr⟩,rfl,rfl⟩

-- Germ results here and throughout on small probes (universe zero).
theorem pivot (i : Precision.Index) {D : Disk} (hd : D.set ⊆ U) :
    Mono ((sheaf i D hd).map f) ∧
    elen (Limits.cokernel ((sheaf i D hd).map f)) = w D.set := by
  obtain ⟨m,-,rfl⟩ := a.exists_lens
  exact m.pivot i hd

end Square

section Entire

open Limits Precision

variable {B : Entire (Ban ℂ S)} {g : B ⟶ B}

/-- Hypotheses of the entire theorem. -/
structure Main (g : B ⟶ B) : Prop where
  nuc : NSeries (g - 𝟙 _)
  reg : ∃ z, ld g z ≠ ⊥

abbrev promote {X Y : Entire (Ban ℂ S)} (h : X ⟶ Y) := (ofEntire ⊤).map h

namespace Main
variable (a : Main g)
include a

lemma square : Square (promote g) (ld g) (Potential.riesz (ld g)) where
  nuclear := JImpl.column a.nuc
  mass := (JImpl.subharmonic a.nuc).riesz_univ a.reg
  logs _ _ := by rw [promote, eval_ofEntire]; rfl

variable (i : Index) (D : Disk)

lemma pivot : Mono ((O i D).map g) ∧
    elen (cokernel ((O i D).map g)) = Potential.riesz (ld g) D.set := by
  rw [← sheaf_ofEntire _ (onTop D)]
  exact a.square.pivot i (onTop D)

variable {W : Ban ℝ S} (hW : W.Finite) (h : Entire.of W.complex ⟶ B)

omit a in
lemma realCol_ker :
    kernelSubobject (realCol i D g h) =
      kernelSubobject (realTo i (promote g) (promote h) (onTop D)) := by
  simp only [realTo, promote,realCol,sheaf_ofEntire]
  exact congrArg (fun p => kernelSubobject (asOfRe i W ≫ Germ.const i D (Entire.of W.complex) ≫
    (O i D).map h ≫ cokernel.π p)) (sheaf_ofEntire i (onTop D) g).symm

omit a in
include hW in
lemma lens_eq (m : Lens (promote g)) :
    colKer g h D = m.realKernel (promote h) D := by
  refine (eq_colKer ?_).symm
  rw [realCol_ker]
  exact m.realKernel_eq _ hW _ (column_ofEntire _ _)

include hW

theorem kernel_asSub :
    asSub i (colKer g h D) = kernelSubobject (realCol i D g h) := by
  obtain ⟨m,-⟩ := a.square.exists_lens
  rw [lens_eq D hW h m,realCol_ker]
  exact m.realKernel_eq _ hW _ (column_ofEntire _ _)

theorem kernel_rank :
    (colKer g h D).quot.rank ≤ Potential.riesz (ld g) D.set := by
  obtain ⟨m,-,e⟩ := a.square.exists_lens
  rw [lens_eq D hW h m,← e]
  exact m.realKernel_rank hW (onTop D) (column_ofEntire _ _)

theorem kernel_disks {J : Type*} [Nonempty J] {E : J → Disk}
    (hd : Directed (· ≥ ·) E) (he : (⋂ j, (E j).set) = D.set) :
    colKer g h D = ⨆ j, colKer g h (E j) := by
  obtain ⟨m,-⟩ := a.square.exists_lens
  simp only [lens_eq _ hW h m]
  exact shrink _ _ hd he

theorem kernel_zero :
    ∀ ht : Tame (colKer g h D).ι.complex,
      (O i D).map (Entire.const ht) ≫
        (O i D).map h ≫ cokernel.π ((O i D).map g) = 0 := by
  obtain ⟨m,-⟩ := a.square.exists_lens
  rw [lens_eq D hW h m,← sheaf_ofEntire i (onTop D) h,← sheaf_ofEntire i (onTop D) g]
  exact m.realKernel_zero i _ (column_ofEntire _ _)

end Main
end Entire

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Impl
