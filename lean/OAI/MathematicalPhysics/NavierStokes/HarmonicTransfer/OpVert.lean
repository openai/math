module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Volume
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalOperators

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set Filter Topology

variable [Scale]

open scoped FastPack

/-! ## Verticality

Proved first for flexible choices of fibers (primed names); then
the frame-specialized versions used in the packet constructions.
This allows us to extract plain-field facts for tiles with no
horizontal structure below, while still giving convenient wrappers
for frames (especially for inference in rewrites).
-/

section
attribute [local instance] Fiber.prod

section

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {a : Tile X} {b : Tile Y}

theorem FVert.fst [Fiber X] : FVert (TrigonometricField.fst (a := a) (b := b)) where
  star_eq _ := rfl
  dt' f := (TrigonometricField.pd_fst (b := b) f Fiber.et).symm
  dz' f := (TrigonometricField.pd_fst (b := b) f Fiber.ez).symm
  point' f _ hy _ h := by
    rw [TrigonometricField.fst_apply f hy]
    exact h _ hy.1 rfl rfl

theorem FVert.slice [Fiber X] (y : Y) : FVert (TrigonometricField.slice (a := a) (b := b) y) where
  star_eq _ := rfl
  dt' f := (TrigonometricField.pd_slice f _ _).symm
  dz' f := (TrigonometricField.pd_slice f _ _).symm
  point' f _ hx _ h := by
    rw [TrigonometricField.slice, TrigonometricField.pull_apply _ _ hx]
    exact h _ ⟨hx, b.clip_mem y⟩ rfl rfl

namespace Band

variable (d : Band)
variable [Fiber X]

theorem fvert_prim : FVert (d.prim (a := a)) :=
  ⟨d.prim_star, d.prim_pd _, d.prim_pd _, fun f _ hx _ h =>
    d.point_prim f hx.1 (fun _ hy => h _ ⟨hx.1, hy⟩ rfl rfl) hx.2⟩

theorem fvert_upper : FVert (d.upper (a := a)) :=
  ⟨d.upper_star, d.upper_pd _, d.upper_pd _, fun f _ hx _ h =>
    d.point_upper f hx.1 (fun _ hy => h _ ⟨hx.1, hy⟩ rfl rfl) hx.2⟩

theorem fvert_integ (l r) : FVert (d.integ (a := a) l r) :=
  ⟨d.integ_star l r, d.integ_pd _ l r, d.integ_pd _ l r, fun f _ hx _ h =>
    d.point_integ f hx (fun _ hy => h _ ⟨hx, hy⟩ rfl rfl) l r⟩

theorem fvert_em {η} (hη : ‖η‖ < d.radius) : FVert (d.em (a := a) η) :=
  ⟨d.em_star hη, d.em_pd hη _, d.em_pd hη _, fun f _ hx _ h =>
    d.point_em f hx.1 (fun _ hy => h _ ⟨hx.1, hy⟩ rfl rfl) hη hx.2⟩

end Band
end

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Fiber X]
variable {a : Tile X}

theorem vert_liftY' : Vert (liftY (a := a)) := FVert.fst.pack

theorem vert_dipY' (y : 𝓡) : Vert (dipY (a := a) y) := (FVert.slice y).pack

theorem vert_priY' : Vert (priY (a := a)) := yBand.fvert_prim.pack

theorem vert_intY' (b : Block) : Vert (intY (a := a) b) := (yBand.fvert_integ _ _).pack

theorem vert_emY' : Vert (emY (a := a)) := (yBand.fvert_em eta_short).pack

theorem vert_lowY' (b : Block) : Vert (lowY (a := a) b) := by
  unfold lowY
  split
  · exact Vert.id.to_zero
  · exact vert_priY'

theorem vert_uppY' (b : Block) : Vert (uppY (a := a) b) := by
  change Vert (fun f => uppY (a := a) b f)
  simp only [uppY_apply, sub_eq_add_neg]
  exact (vert_liftY'.comp (vert_intY' b)).add (vert_lowY' b).neg

theorem vert_totalY' : VertMany (totalY (a := a)) := by
  change VertMany (fun f => totalY (a := a) f)
  simp only [totalY_apply]
  exact VertMany.sumIndices vert_intY' _

theorem vert_startY' (i : Block) : VertMany (startY (a := a) i) := by
  change VertMany (fun f => startY (a := a) i f)
  simp only [startY_apply]
  exact ((VertMany.sumIndices vert_intY' _).post vert_liftY').add
    ((vert_lowY' i).atIndex i)

variable [CellCap a]

theorem vert_liftQ' : Vert (liftQ (a := a)) := FVert.fst.pack

theorem vert_dipQ' (q : 𝓡) : Vert (dipQ (a := a) q) := (FVert.slice q).pack

theorem vert_loQ' : Vert (loQ (a := a)) := a.qBand.fvert_prim.pack

theorem vert_hiQ' : Vert (hiQ (a := a)) := a.qBand.fvert_upper.pack

theorem vert_intQ' : Vert (intQ (a := a)) := (a.qBand.fvert_integ _ _).pack

theorem vert_priQ' (s : Strip) : Vert (priQ (a := a) s) := by
  unfold priQ
  split
  · exact vert_hiQ'
  · exact vert_loQ'

theorem vert_totalQ' : VertMany (totalQ (a := a)) := by
  change VertMany (fun f => totalQ (a := a) f)
  simp only [totalQ_apply]
  exact VertMany.sumIndices (fun _ => vert_intQ') _

theorem vert_startQ' (i : Strip) : VertMany (startQ (a := a) i) := by
  change VertMany (fun f => startQ (a := a) i f)
  simp only [startQ_apply]
  exact ((VertMany.sumIndices (fun _ => vert_intQ') _).post vert_liftQ').add
    ((vert_priQ' i).atIndex i)

variable {Z : Type} {Z₀ : ℕ → Type}
  [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [Fiber Z]
variable {c : Tile Z}

abbrev VertVol' (u : a.Vol → Packet c) :=
  VertVia (fun (f : a.Vol) (i : Block × Strip) => f i.1 i.2) (fun g f b s => g (f b s)) u

theorem vert_slot' (b : Block) (s : Strip) : VertVol' (a := a) (fun f => f b s) :=
  VertVia.single (fun _ _ _ => rfl) Vert.id (b, s)

theorem VertMany.onBlock' {u : (Strip → a.Qpkt) → Packet c}
    (h : VertMany u) (b : Block) : VertVol' (a := a) (fun f => u (f b)) :=
  h.after (vert_slot' b)

theorem vert_effY' : VertMany (effY (a := a)) := by
  change VertMany (fun f => effY (a := a) f)
  simp only [effY_apply]
  exact vert_totalQ'.post vert_emY'

theorem vert_effV' (b : Block) : VertVol' (a := a) (fun f => effV f b) := by
  simp only [effV_apply]
  exact vert_effY'.onBlock' b

theorem VertMany.afterEff' {u : (Block → a.Ypk) → Packet c}
    (h : VertMany u) : VertVol' (a := a) (fun f => u (effV f)) :=
  h.after vert_effV'

theorem vert_totalV' : VertVol' (totalV (a := a)) := by
  change VertVol' (a := a) (fun f => totalV f)
  simp only [totalV_apply]
  exact vert_totalY'.afterEff'

theorem vert_liftV' (b : Block) (s : Strip) : Vert (fun f => liftV (a := a) f b s) := by
  simp only [liftV_apply]
  exact vert_liftQ'.comp vert_liftY'

theorem vert_mount' (b : Block) (s : Strip) : VertVol' (a := a) (fun f => mount f b s) := by
  simp only [mount_apply]
  exact ((vert_startY' b).afterEff'.post vert_liftQ').add
    (((vert_startQ' s).onBlock' b).smul norm_eta_le_one)

end

section
/-! Ordinary frame specializations. -/

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X]
variable {a : Tile X}

theorem vert_liftY : Vert (liftY (a := a)) := vert_liftY'

theorem vert_dipY (y : 𝓡) : Vert (dipY (a := a) y) := vert_dipY' y

theorem vert_priY : Vert (priY (a := a)) := vert_priY'

theorem vert_intY (b : Block) : Vert (intY (a := a) b) := vert_intY' b

theorem vert_emY : Vert (emY (a := a)) := vert_emY'

theorem vert_uppY (b : Block) : Vert (uppY (a := a) b) := vert_uppY' b

theorem vert_totalY : VertMany (totalY (a := a)) := vert_totalY'

theorem vert_startY (i : Block) : VertMany (startY (a := a) i) := vert_startY' i

variable [CellCap a]

theorem vert_liftQ : Vert (liftQ (a := a)) := vert_liftQ'

theorem vert_dipQ (q : 𝓡) : Vert (dipQ (a := a) q) := vert_dipQ' q

theorem vert_loQ : Vert (loQ (a := a)) := vert_loQ'

theorem vert_hiQ : Vert (hiQ (a := a)) := vert_hiQ'

theorem vert_intQ : Vert (intQ (a := a)) := vert_intQ'

theorem vert_priQ (s : Strip) : Vert (priQ (a := a) s) := vert_priQ' s

theorem vert_totalQ : VertMany (totalQ (a := a)) := vert_totalQ'

variable {Z : Type} {Z₀ : ℕ → Type}
  [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [Frame Z]
variable {c : Tile Z}

abbrev VertVol (u : a.Vol → Packet c) :=
  VertVia (fun (f : a.Vol) (i : Block × Strip) => f i.1 i.2) (fun g f b s => g (f b s)) u

theorem vert_slot (b : Block) (s : Strip) : VertVol (a := a) (fun f => f b s) :=
  vert_slot' b s

theorem VertMany.onBlock {u : (Strip → a.Qpkt) → Packet c}
    (h : VertMany u) (b : Block) : VertVol (a := a) (fun f => u (f b)) :=
  VertMany.onBlock' h b

theorem vert_totalV : VertVol (totalV (a := a)) :=
  vert_totalV'

theorem vert_liftV (b : Block) (s : Strip) : Vert (fun f => liftV (a := a) f b s) :=
  vert_liftV' b s

theorem vert_mount (b : Block) (s : Strip) : VertVol (a := a) (fun f => mount f b s) :=
  vert_mount' b s

end

/-! ## Plain fields

We extract the action on a single mode, retaining commutations and
pointwise estimates. For this the base needn't be framed: choose a
custom fiber querying a particular base point, and with arbitrary
horizontal derivative direction.
-/

attribute [local instance] Fiber.prod

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {a : Tile X} [CellCap a]

section

variable [Fiber X] {Y : Type} {Y₀ : ℕ → Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [Fiber Y]
variable {c : Tile Y}

open Fiber (t z et)

private structure Parts (u : a.Vol → Packet c) (L : a.FVol → TrigonometricField c) : Prop where
  coeff : ∀ f i, u f i = L (coeffV i f)
  pd : ∀ f, TrigonometricField.pd et (L f) = L (fun b s => TrigonometricField.pd et (f b s))
  comm : ∀ f, L (star f) = star (L f)
  point : ∀ f {y}, y ∈ c.dom → ∀ {r : ℝ},
    (∀ b s x, x ∈ a.qSlab.dom → t x = t y → z x = z y → ‖f b s x‖ ≤ r) →
    ‖L f y‖ ≤ r

private theorem mkParts {u : a.Vol → Packet c} {L : a.FVol → TrigonometricField c}
    (hu : VertVol' u) (h : ∀ f, L f = u (singleV 0 f) 0) :
    Parts u L := by
  obtain ⟨m, hm, em⟩ := hu.decomp
  choose n hn en using hm
  have u_eq (f) (i) : u f i = ∑ j, n j (f j.1 j.2 i) := by
    simp only [em, Pack.sum_apply, en]
  have L_eq (f) : L f = ∑ j, n j (f j.1 j.2) := by
    simp only [h, u_eq, singleV_apply, Pack.single_self]
  constructor
  · intro f i; simp only [u_eq, L_eq, coeffV_apply]
  · intro f; rw [L_eq, map_sum, L_eq]
    exact Finset.sum_congr rfl fun j _ => ((hn j).dt' _).symm
  · intro f; rw [L_eq, L_eq, star_sum]
    exact Finset.sum_congr rfl fun j _ => (hn j).star_eq _
  · intro f y hy r hf
    rw [h]
    apply hu.point' _ hy
    intro j x hx ht hz
    simpa only [singleV_apply, Pack.single_self] using hf _ _ x hx ht hz

private theorem total_parts : Parts (a := a) totalV totalF :=
  mkParts vert_totalV' totalF_eq

private theorem mount_parts (b : Block) (s : Strip) :
    Parts (a := a) (fun f => mount f b s) (fun f => mountF f b s) :=
  mkParts (vert_mount' b s) (fun f => by rw [mountF_eq, coeffV_apply])

end

open Classical in
private abbrev focus (v x : X) : Fiber X where
  t y := if y = x then 1 else 0
  z _ := 0
  et := v
  ez := v

theorem totalV_coeff (f : a.Vol) (i) : totalV f i = totalF (coeffV i f) := by
  let := focus (0 : X) 0
  exact total_parts.coeff f i

theorem coeffV_mount (f : a.Vol) (i) : coeffV i (mount f) = mountF (coeffV i f) := by
  let := focus (0 : X) 0
  funext b s; rw [coeffV_apply]; exact (mount_parts b s).coeff f i

theorem pd_totalF (f : a.FVol) (v : X) :
    TrigonometricField.pd v (totalF f) = totalF
      (fun b s => TrigonometricField.pd ((v, 0), 0) (f b s)) := by
  let := focus v 0
  exact total_parts.pd f

theorem pd_mountF (f : a.FVol) (v : X) (b s) :
    TrigonometricField.pd ((v, 0), 0) (mountF f b s) =
      mountF (fun j i => TrigonometricField.pd ((v, 0), 0) (f j i)) b s := by
  let := focus v 0
  exact (mount_parts b s).pd f

theorem totalF_star (f : a.FVol) : totalF (star f) = star (totalF f) := by
  let := focus (0 : X) 0
  exact total_parts.comm f

theorem mountF_star (f : a.FVol) : mountF (star f) = star (mountF f) := by
  let := focus (0 : X) 0
  funext b s; exact (mount_parts b s).comm f

section

variable (f : a.FVol) {x : X} (hx : x ∈ a.dom) {r : ℝ}
  (hf : ∀ b s y, y ∈ yBand.dom → ∀ q ∈ qBand.dom, ‖f b s ((x, y), q)‖ ≤ r)

open Classical in
omit [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X] in
private theorem eq_focus {x' : X}
    (h : (if x' = x then 1 else (0 : 𝓡)) = if x = x then 1 else 0) : x' = x := by
  by_contra h'
  simp [h'] at h

include hx hf

theorem point_totalF : ‖totalF f x‖ ≤ r := by
  let := focus 0 x
  refine total_parts.point f hx (fun b s ((x', y), q) hy ht _ => ?_)
  cases eq_focus (x' := x') (x := x) ht
  exact hf _ _ _ hy.1.2 _ hy.2

theorem point_mountF (b s) {y q} (hy : y ∈ yBand.dom) (hq : q ∈ qBand.dom) :
    ‖mountF f b s ((x, y), q)‖ ≤ r := by
  let := focus 0 x
  refine (mount_parts b s).point f (y := ((x, y), q)) ⟨⟨hx, hy⟩, hq⟩
    (fun c t ((x', y'), q') hz ht _ => ?_)
  cases eq_focus (x' := x') (x := x) ht
  exact hf _ _ _ hz.1.2 _ hz.2

end

open TrigonometricField (pdn Rate)

theorem pdn_totalF (f : a.FVol) (v : X) (n) :
    pdn v n (totalF f) = totalF (fun b s => pdn ((v, 0), 0) n (f b s)) := by
  induction n with
  | zero => simp only [TrigonometricField.pdn_zero]
  | succ n ih => simp only [TrigonometricField.pdn_succ', ih, pd_totalF]

theorem pdn_mountF (f : a.FVol) (v : X) (n b s) :
    pdn ((v, 0), 0) n (mountF f b s) =
      mountF (fun c t => pdn ((v, 0), 0) n (f c t)) b s := by
  induction n with
  | zero => simp only [TrigonometricField.pdn_zero]
  | succ n ih => simp only [TrigonometricField.pdn_succ', ih, pd_mountF]

section
variable {v : X} {r : X → ℝ} {f : a.FVol} (hr : ∀ x ∈ a.dom, 0 ≤ r x)
  (hf : ∀ b s, Rate ((v, 0), 0) (fun p => r p.1.1) (f b s))
include hr hf

private theorem uniform : ∃ A, ∀ b s, ∀ x ∈ a.dom, ∀ y ∈ yBand.dom, ∀ q ∈ qBand.dom,
    TrigonometricField.RateAt ((v, 0), 0) (r x) (f b s) ((x, y), q) A := by
  choose M hM using hf
  obtain ⟨A, hA⟩ := (finite_range (Function.uncurry M)).bddAbove
  refine ⟨A, fun b s x hx y hy q hq =>
    (hM b s ((x, y), q) ⟨⟨hx, hy⟩, hq⟩).mono_amp (hr x hx) (hA ⟨(b, s), rfl⟩)⟩

theorem rate_totalF : Rate v r (totalF f) := by
  obtain ⟨A, h⟩ := uniform hr hf
  refine ⟨A, fun x hx n => ?_⟩
  rw [pdn_totalF]
  exact point_totalF _ hx (fun b s y hy q hq => h b s x hx y hy q hq n)

theorem rate_mountF (b s) :
    Rate ((v, 0), 0) (fun p => r p.1.1) (mountF f b s) := by
  obtain ⟨A, h⟩ := uniform hr hf
  refine ⟨A, fun ((x, y), q) hx n => ?_⟩
  rw [pdn_mountF]
  exact point_mountF _ hx.1.1 (fun c t y hy q hq => h c t x hx.1.1 y hy q hq n)
    b s hx.1.2 hx.2

end

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
