module
public import OAI.NumberTheory.BSD.C10.Scan.Mold
public import OAI.NumberTheory.BSD.C10.Scan.Pick

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Filter
open scoped Topology

namespace OAI.NumberTheory.BSD

namespace Facet.Zs
variable {G : PhaseGroup} {f : Facet} {I : Type}

def vv (z : f.Zs I G) : ZSeq I G := ⟨fun i => f.label (z i), z.compact⟩

theorem vv_ver (z : Facet.ver.Zs I G) : z.vv = z := rfl
theorem vv_hor (z : Facet.hor.Zs I G) : z.vv = 1 := rfl

@[simp] theorem vv_apply (z : f.Zs I G) (i) : z.vv i = f.label (z i) := rfl
@[simp] theorem lim_vv (z : f.Zs I G) (u) : z.vv.lim u = z.lim u := rfl
@[simp] theorem vv_one : (1 : f.Zs I G).vv = 1 := ext fun _ => f.label_one
theorem vv_mul (z w : f.Zs I G) : (z*w).vv = z.vv * w.vv :=
  ext fun _ => f.label_mul ..

end Facet.Zs

namespace C10

variable {G : PhaseGroup} {I : Type}

@[implicit_reducible] def Mask (D : Deck G) (X : I → D.A.N.Obj) :=
  ∀ i, ℕ → Mold D (X i)

namespace Mask

variable {D : Deck G} {X Y : I → D.A.N.Obj} {f : Facet} {u : Ultrafilter I}

theorem ext {K L : Mask D X} (h : ∀ i j, K i j = L i j) : K = L :=
  funext fun i => funext (h i)

variable (K : Mask D X)

def Good : Prop := ∀ i j, (K i j).Good

structure Light (u : Ultrafilter I) : Prop where
  good : K.Good
  full : Tendsto (fun p : (_ : I) × ℕ => (X p.1).vol - len (K p.1 p.2).cut) (plusJ u) (𝓝 0)
  mom : Tendsto (fun p : (_ : I) × ℕ => (K p.1 p.2).mom) (plusJ u) (𝓝 0)

structure Pure (f : Facet) : Prop where
  ver : f = .ver → ∀ i j, K i j = K i 0
  hor : f = .hor → ∀ i, Tendsto (fun j => (X i).vol - len (K i j).cut) free (𝓝 0)

def tr (z : ZSeq I G) : Mask D X :=
  fun i j => (K i j).tr (z i)

@[simp] theorem tr_apply (z : ZSeq I G) (i j) :
    K.tr z i j = (K i j).tr (z i) := rfl

def via (e : ∀ i, X i ≅ₒ Y i) : Mask D Y :=
  fun i j => (K i j).via (e i).hom

@[simp] theorem via_apply (e : ∀ i, X i ≅ₒ Y i) (i j) :
    K.via e i j = (K i j).via (e i).hom := rfl

@[simp] theorem via_refl :
    K.via (fun _ => .refl _) = K :=
  ext fun i j => (K i j).via_id

theorem via_trans {T : I → D.A.N.Obj} (e : ∀ i, X i ≅ₒ Y i) (d : ∀ i, Y i ≅ₒ T i) :
    K.via (fun i => (e i).trans (d i)) = (K.via e).via d :=
  ext fun i j => (K i j).via_comp (e i).hom (d i).hom

variable {K}

section Blank
variable (D) (X : I → D.A.N.Obj)

def blank : Mask D X := fun i _ => .blank D (X i)

@[simp] theorem blank_apply (i j) : blank D X i j = .blank D (X i) := rfl

theorem good_blank : (blank D X).Good := fun _ _ => Mold.good_blank ..

theorem light_blank (u : Ultrafilter I) : (blank D X).Light u where
  good := good_blank D X
  full := by simp
  mom := by simp

theorem pure_blank (f) : (blank D X).Pure f where
  ver _ _ _ := rfl
  hor _ _ := by simp

@[simp] theorem tr_blank (z : ZSeq I G) : (blank D X).tr z = blank D X :=
  ext fun _ _ => Mold.tr_blank ..

end Blank

@[simp] theorem via_blank (e : ∀ i, X i ≅ₒ Y i) :
    (blank D X).via e = blank D Y :=
  ext fun i _ => Mold.via_blank (e i).surjective

namespace Good
variable (h : K.Good)
include h

theorem tr (z) : (K.tr z).Good := fun i j => (h i j).tr _

theorem via (e : ∀ i, X i ≅ₒ Y i) : (K.via e).Good :=
  fun i j => (h i j).via _

theorem tr_via (e : ∀ i, X i ≅ₒ Y i) (z) :
    (K.via e).tr z = (K.tr z).via e :=
  ext fun i j => (h i j).tr_via ..

theorem tr_one : K.tr 1 = K := ext fun i j => (h i j).tr_one

theorem tr_tr (z w) : (K.tr z).tr w = K.tr (z*w) := ext fun i j => (h i j).tr_tr ..

end Good

theorem Light.tr (h : K.Light u) (z) : (K.tr z).Light u where
  good := h.good.tr _
  full := h.full.congr fun p => by rw [tr_apply, (h.good ..).len_tr]
  mom := by
    have hz : Tendsto (fun p : (_ : I) × ℕ => Z.freq (z p.1))
        (plusJ u) (𝓝 (z.lim u).freq) :=
      (Z.continuous_freq.continuousAt.tendsto.comp (z.tendsto_lim u)).comp tendsto_uSum_fst
    have hm := hz.mul h.mom
    rw [mul_zero] at hm
    exact hm.congr fun _ => ((h.good ..).mom_tr _).symm

theorem Light.via (h : K.Light u) (e : ∀ i, X i ≅ₒ Y i) : (K.via e).Light u where
  good := h.good.via e
  full := h.full.congr fun p => by
    rw [via_apply, Mold.len_via _ (e _).injective, (e _).vol_eq]
  mom := h.mom.congr fun p => by rw [via_apply, Mold.mom_via _ (e _).injective]

theorem Pure.tr (h : K.Pure f) (hg : K.Good) (z) : (K.tr z).Pure f where
  ver hf i j := by rw [tr_apply, tr_apply, h.ver hf i j]
  hor hf i := (h.hor hf i).congr fun j => by rw [tr_apply, (hg ..).len_tr]

theorem Pure.via (h : K.Pure f) (e : ∀ i, X i ≅ₒ Y i) : (K.via e).Pure f where
  ver hf i j := by rw [via_apply, via_apply, h.ver hf i j]
  hor hf i := (h.hor hf i).congr fun j => by
    rw [via_apply, Mold.len_via _ (e _).injective, (e _).vol_eq]

/-- Descend full-rank convergence to outer index in vertical case. -/
theorem Light.full_ver (h : K.Light u) (hp : K.Pure .ver) :
    Tendsto (fun i => (X i).vol - len (K i 0).cut) u (𝓝 0) := by
  refine (tendsto_uSum_iff ?_).mp h.full
  exact .of_forall fun i => tendsto_const_nhds.congr fun j => by
    change _ = _ - len (K i j).cut
    rw [hp.ver rfl i j]

/-- Comparison data for liftability, relative to given clear representatives.
As `MoldLift` in Scan (without the outer linkage). -/
structure Up (K : Mask D X) (u : Ultrafilter I) (f : Facet)
    (c : ∀ i, (X i).Cut) (d : ℝ) where
  cut (i : I) (j : ℕ) : (D.A.nG.obj (X i)).Cut
  code (i j) : D.Code (D.A.nb (X i)) (cut i j)
  le (i j) : cut i j ≤ (K i j).cut
  ver : f = .ver → ∀ i j, cut i j = cut i 0
  hor : f = .hor → ∀ i, Tendsto (cut i) free (𝓝 (D.A.nG.cut (c i)))
  close : Tendsto (fun p : (_ : I) × ℕ => dist (cut p.1 p.2) (D.A.nG.cut (c p.1))) (plusJ u) (𝓝 0)
  lower (ε : ℝ) (hε : 0 < ε) : ∀ᶠ p in (plusJ u).toFilter, d - ε ≤ (K p.1 p.2).d (cut p.1 p.2)

variable {c : ∀ i, (X i).Cut} {d : ℝ} (L : K.Up u f c d)

theorem Up.close_ver (hf : f = .ver) :
    Tendsto (fun i => dist (L.cut i 0) (D.A.nG.cut (c i))) u (𝓝 0) := by
  refine (tendsto_uSum_iff ?_).mp L.close
  exact .of_forall fun i => tendsto_const_nhds.congr fun j =>
    congrArg (dist · _) (L.ver hf i j).symm

theorem Up.tr_le (h : K.Good) (i j) (z : Z G) :
    D.tr (D.A.nb (X i)) (L.cut i j) z ≤ ((K i j).tr z).cut :=
  (D.tr_le_tr (L.code i j) (h i j).code z).mpr (L.le i j)

theorem Up.tr_dist (i j) (z : Z G) :
    dist (D.tr (D.A.nb (X i)) (L.cut i j) z) (D.A.nG.cut (c i)) =
      dist (L.cut i j) (D.A.nG.cut (c i)) := by
  have hc := D.A.clear_nG_cut (c i)
  simpa only [D.tr_clear hc] using D.dist_tr (L.code i j) (D.code_clear hc) z

end Mask
end C10
end OAI.NumberTheory.BSD
