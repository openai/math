module
public import OAI.NumberTheory.EllipticRank.Oscillator.Raw
public import OAI.NumberTheory.EllipticRank.XTR.Whole
public import OAI.NumberTheory.RankCircuits.Tally.Tactic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}

/-- Integer grid price. -/
@[internal,trop_unfold] def δ : ℝˢ := (Q 2000000)⁻¹

@[internal] def steps (i : ℕ) : ℤˢ :=
  ★[r := QN i, p := QN 2000000]((r : ℤ) * p)

@[trop_trigger steps] theorem steps_eq (i : ℕ) : (steps i : ℝˢ) = Q i * Q 2000000 := by
  unfold Q
  standardize; push_cast; rfl

theorem steps_pos (i : ℕ) : 0 < steps i := by
  exact_mod_cast (show (0:ℝˢ) < steps i by trop [Q_pos i, steps_eq i])

@[trop_unfold] abbrev jumbo := steps 1240000
@[trop_unfold] abbrev short := steps 980

/-- An integer-grid raw flag. -/
abbrev Dust (z : Archive) := {x : z.rawDeck.Flag // x.ZOn (-jumbo) jumbo}

namespace Dust

variable (x : Dust z)

/-- The flag after scaling the grid. `valPt` projects into the view Z. -/
def toRaw := x.val.scale δ

def Box (r : ℤˢ) := x.val.ZOn (-r) r

theorem box : x.Box jumbo := x.property

@[legal] theorem legal_toRaw : Legal (@toRaw z) := by unfold toRaw; legal

theorem toRaw_box (i) (b : x.Box (steps i)) : x.toRaw.box (Q i) := by
  unfold toRaw
  have h := b.within
  rw [show ((-steps i : ℤˢ) : ℝˢ) = -(steps i : ℝˢ) by standardize; push_cast; rfl] at h
  have q : x.val.box (steps i) := h
  have e : max δ 0 * steps i = Q i := by
    rw [steps_eq,max_eq_left (by trop)]
    unfold δ
    have := Q_pos 2000000
    field_simp
  exact e ▸ q.scale _

theorem fits : x.toRaw.Fits topS :=
  ⟨_, by trop,x.toRaw_box _ x.box⟩

def valPt : z.Z.Pt := z.Z.project _ x.fits

@[legal] theorem legal_valPt : Legal (@valPt z) := by unfold valPt; legal

theorem projects : z.Z.Projects x.toRaw x.valPt :=
  z.Z.projects_project ..

theorem val_box (i) (m : i ≤ 1240000) (b : x.Box (steps i)) :
    x.valPt.box (topS.res (Q i)) := by
  refine x.projects.box ?_ (x.toRaw_box i b)
  have := Q_strictMono.monotone m
  rtrop [Q_pos i]

theorem cut (t) : x.toRaw.cut t = x.val.cut (t/δ) :=
  Flag.cut_scale (by trop)

end Dust

theorem easy : -jumbo ≤ jumbo :=
  neg_le_self (steps_pos _).le

theorem mbig (z : Archive) : z.main.G.Mod jumbo :=
  by trop [steps_eq 1240000]

theorem mneg (z : Archive) : z.main.G.Mod ((-jumbo : ℤˢ) : ℝˢ) := by
  rw [show ((-jumbo : ℤˢ) : ℝˢ) = -(jumbo : ℝˢ) by standardize; push_cast; rfl]
  exact (mbig z).neg

def net (z : Archive) : Grain z.main.G :=
  ZSeg.grain _ _ _ easy (mneg z) (mbig z)

def scaled (z : Archive) : Grain z.main.G :=
  (net z).map (fun t => max δ 0 * t) (fun _ h => by trop [(net z).mod h])

theorem Dust.on_net (x : Dust z) : x.val.On (net z) :=
  x.property.on easy (mneg z) (mbig z)

theorem Dust.on (x : Dust z) : x.toRaw.On (scaled z) :=
  x.on_net.scale (fun _ h => Grain.mem_map.mpr ⟨_,h,rfl⟩)

namespace Dust

def null (z : Archive) : Dust z :=
  ⟨0, Flag.zOn_zero.mono (neg_nonpos.mpr (steps_pos _).le) (steps_pos _).le⟩

@[simp] theorem val_null : (null z).val = 0 := rfl

@[simp] theorem valPt_null : (null z).valPt = 0 := by
  have h := (null z).projects
  simp only [toRaw,val_null] at h
  have e : ((0 : z.rawDeck.Flag).scale δ) = 0 := by
    ext1 t
    simp only [Flag.cut_scale (by trop : 0 < δ),Flag.cut_zero,
      div_le_iff₀ (by trop : 0 < δ),zero_mul]
  rw [e] at h
  exact h.uniq (.zero _)
