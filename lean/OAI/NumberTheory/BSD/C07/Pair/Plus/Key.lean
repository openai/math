module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.LineFit
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Canonical
public import OAI.NumberTheory.BSD.C05.GeoMark.Defs

/-!
# Playing a marker on one axis

The conversion between marker labels and actual sections in one-axis
degrees, via `MarkPlace`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD

open C07

variable {c : Color}

namespace Axis

def unary (z : Axis) : MarkPlace Unit := ⟨axisEmb z⟩

structure Fits (z : Axis) (c : Color) : Prop where
  color : z.color = c
  div : z.div = true

variable (z : Axis)

@[simp] theorem unary_apply (u : Unit) : z.unary u = z := rfl

@[simp] theorem unary_scope : z.unary.scope = {z} := by
  ext
  simp [MarkPlace.mem_scope, eq_comm]

theorem unary_put (A : Herm Unit ℚ) :
    z.unary.put A = z.w (A () ()) := by
  refine z.unary.ext_on z.unary (z.unary.in_put A) (FMat.In.w (by simp)) ?_
  intro i j
  rw [MarkPlace.put_apply, unary_apply, w_self]

theorem unary_put_unitWt (q : ℚ) :
    z.unary.put (unitWt q) = z.w q := by
  rw [unary_put, unitWt_apply]

variable {z}

theorem Fits.uniform (h : z.Fits c) : Uniform {z} c := by
  simp [Uniform, AllDiv, h.div, h.color]

theorem Fits.unary (h : z.Fits c) : z.unary.Uniform c := by
  rw [MarkPlace.Uniform, unary_scope]
  exact h.uniform

end Axis

theorem Uniform.fits {J : Scope} (h : Uniform J c) {z : Axis} (hz : z ∈ J) :
    z.Fits c :=
  ⟨h.1 hz, h.2 hz⟩

namespace C07

theorem fits_vAxis : (vAxis c).Fits c := ⟨rfl,rfl⟩

theorem fits_hAxis : (hAxis c).Fits c := ⟨rfl,rfl⟩

variable {E : Geo}

def key (z : Axis) (a : (geoMarkAlg E c).Lbl Unit) : MarkVal :=
  z.unary.read a

def keyOut (E : Geo) (c : Color) (z : Axis) (q : ℚ) (s : MarkVal) :
    (geoMarkAlg E c).Lbl Unit :=
  z.unary.write E c (unitWt q) s

variable (z : Axis) (a b : (geoMarkAlg E c).Lbl Unit)

@[simp] theorem wt_keyOut (q s) : (keyOut E c z q s).wt = unitWt q :=
  MarkPlace.wt_write ..

@[simp] theorem qwt_keyOut (q s) : (keyOut E c z q s).qwt = q := by
  rw [MarkAlg.Lbl.qwt, wt_keyOut, unitWt_apply]


attribute [-instance] IntermediateField.instSMulSubtypeMem IntermediateField.instModuleSubtypeMem

@[simp] theorem key_one : key z (1 : (geoMarkAlg E c).Lbl Unit) = 1 :=
  MarkPlace.read_one ..

@[simp] theorem key_zero (A) : key z ((geoMarkAlg E c).zero A) = 0 :=
  MarkPlace.read_zero ..

@[simp] theorem key_mul : key z (a*b) = key z a * key z b :=
  MarkPlace.read_mul ..

@[simp] theorem key_add (h) : key z (a.add b h) = key z a + key z b :=
  MarkPlace.read_add ..

@[simp] theorem key_smul (r : Kalg) : key z (r • a) = r • key z a :=
  MarkPlace.read_smul ..

@[simp] theorem key_scalar (r : Kalg) :
    key z ((geoMarkAlg E c).scalar Unit r) = algebraMap Kalg MarkVal r :=
  MarkPlace.read_scalar ..

theorem key_addRel {a b d : (geoMarkAlg E c).Lbl Unit} (h : a.AddRel b d) :
    key z a + key z b = key z d :=
  MarkPlace.read_addRel _ h

end C07

namespace Axis.Fits

variable {E : Geo} {z : Axis} (h : z.Fits c) (a b : (geoMarkAlg E c).Lbl Unit)

include h

theorem key_eq : key z a = key z b ↔ a.val = b.val := h.unary.read_eq a b

theorem key_eq_zero : key z a = 0 ↔ a.val = 0 := by
  simpa using h.key_eq a ((geoMarkAlg E c).zero a.wt)

theorem key_coprime : IsCoprime (key z a) (key z b) ↔ IsCoprime a.val b.val := by
  rw [← noBase_iff_isCoprime]
  exact h.unary.noBase_read a b


theorem label_ext {a b : (geoMarkAlg E c).Lbl Unit} (hw : a.qwt = b.qwt)
    (he : key z a = key z b) : a = b := by
  refine h.unary.label_ext ?_ he
  rw [a.wt_unit_eq, b.wt_unit_eq, hw]

theorem keyOut_key : keyOut E c z a.qwt (key z a) = a := by
  rw [keyOut, ← a.wt_unit_eq]
  exact h.unary.write_read a

theorem eq_keyOut {q : ℚ} {s : MarkVal} (hw : a.qwt = q) (he : key z a = s) :
    a = keyOut E c z q s := by
  rw [← hw, ← he, h.keyOut_key]

theorem keyOut_one : keyOut E c z 0 1 = 1 :=
  (h.eq_keyOut 1 (by simp) (by simp)).symm

theorem keyOut_zero (q : ℚ) :
    keyOut E c z q 0 = (geoMarkAlg E c).zero (unitWt q) :=
  (h.eq_keyOut _ (by simp [MarkAlg.Lbl.qwt]) (by simp)).symm

variable [GeoMarkAlg]

theorem key_mem : key z a ∈ marks E (z.w a.qwt) := by
  have := h.unary.read_mem a
  rw [z.unary_put] at this
  exact this

theorem key_keyOut {q : ℚ} {s : MarkVal} (hs : s ∈ marks E (z.w q)) :
    key z (keyOut E c z q s) = s :=
  h.unary.read_write (by rwa [z.unary_put_unitWt])

variable {q q' : ℚ} {s t : MarkVal}

theorem keyOut_mul (hs : s ∈ marks E (z.w q)) (ht : t ∈ marks E (z.w q')) :
    keyOut E c z (q+q') (s*t) = keyOut E c z q s * keyOut E c z q' t :=
  (h.eq_keyOut _ (by simp) (by rw [key_mul, h.key_keyOut hs, h.key_keyOut ht])).symm

theorem keyOut_add (hs : s ∈ marks E (z.w q)) (ht : t ∈ marks E (z.w q)) :
    (keyOut E c z q s).AddRel (keyOut E c z q t) (keyOut E c z q (s+t)) := by
  refine h.unary.addRel_iff.mpr ⟨by simp, by simp, ?_⟩
  change key z _ + key z _ = key z _
  rw [h.key_keyOut hs, h.key_keyOut ht, h.key_keyOut ((marks _ _).add_mem hs ht)]

theorem keyOut_smul (r : Kalg) (hs : s ∈ marks E (z.w q)) :
    keyOut E c z q (r • s) = r • keyOut E c z q s :=
  (h.eq_keyOut _ (by simp) (by rw [key_smul, h.key_keyOut hs])).symm

theorem keyOut_pencil (hq : 0 < q) (hs : s ∈ marks E (z.w q)) (ht : t ∈ marks E (z.w q))
    (hst : IsCoprime s t) :
    (keyOut E c z q s).Pencil (keyOut E c z q t) := by
  refine ⟨⟨by simp, (h.key_coprime _ _).mp ?_⟩, ?_⟩
  · rwa [h.key_keyOut hs, h.key_keyOut ht]
  · rwa [wt_keyOut, unitWt_rankOne]

end Axis.Fits
end OAI.NumberTheory.BSD
