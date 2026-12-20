module
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Live
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Surrogate
public import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Beam

/-!
# Surrogate replacement with independent horizontal spectators

Application of the abstract surrogate lemma, via cylinders to a
larger product carrying both vertical and surrogate slot. In the
smaller products each woven grid pairs one of the two packet systems
with a **reed** (finitely many cuts on horizontal factor; vertical
label per cut).

Technical convenience: we append the surrogate slot strictly at right;
it commutes strictly with horizontal spectators. The vertical slot
stays strictly at left.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Compare
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR
attribute [local instance] Coh.blFrac

public structure Reed (W : Coh) (Λ ι : Type*) where
  s : Finset ι
  g : ι → Λ
  cut : ι → W.C.Back.Cut

variable {W : Coh} {Λ ι κ : Type*} {v : W.Place} {h : ℝ}
  {V G : Pane W Λ} {X Y : W.C.Back.Ob}

public structure Pane.Sound (V : Pane W Λ) (v : W.Place) (h : ℝ) : Prop where
  live : Live v h V.obj
  strong (g t) : Strong v h V.obj (V.pkt g t)

public theorem Pane.Sound.le [BackAPI] (a : V.Sound v h) (g t) :
    V.pkt g t ≤ V.obj.full := (a.strong g t).le

namespace Reed
variable {R : Reed W Λ ι} {R' : Reed W Λ κ}

@[expose] public def On (R : Reed W Λ ι) (X : W.C.Back.Ob) : Prop :=
  ∀ i ∈ R.s, R.cut i ≤ X.full

@[expose] public def extR (R : Reed W Λ ι) (Y : W.C.Back.Ob) : Reed W Λ ι :=
  ⟨R.s, R.g, fun i => R.cut i ⊛ Y.full⟩

@[expose] public def woven (R : Reed W Λ ι) (V : Pane W Λ) (t : ℝ) : W.C.Back.Cut :=
  R.s.sup fun i => V.pkt (R.g i) t ⊛ R.cut i

variable [BackAPI] {t : ℝ}

public theorem On.extR (r : R.On X) (Y : W.C.Back.Ob) :
    (R.extR Y).On (X*Y) :=
  fun i hi => Cut.rmul_le_full (r i hi) le_rfl

public theorem On.woven_le (r : R.On X) (a : V.Sound v h) (t) :
    R.woven V t ≤ (V.obj*X).full :=
  Finset.sup_le fun i hi => Cut.rmul_le_full (a.le ..) (r i hi)

variable [BackLocal] [W.Strict]

public theorem On.woven_extR (r : R.On X) (a : V.Sound v h)
    (x : Live v h X) (y : Live v h Y) (t) :
    (R.extR Y).woven V t = R.woven V t ⊛ Y.full := by
  unfold woven
  rw [((a.live.mul x).lat_right y).fSup
    (fun i hi => Cut.rmul_le_full (a.le ..) (r i hi))]
  exact Finset.sup_congr rfl fun i hi =>
    (Cut.rmul_assoc (a.le ..) (r i hi) le_rfl).symm

end Reed

public theorem shuffle [BackAPI] {A B C : W.C.Back.Ob} {u y z : W.C.Back.Cut}
    (p : B.Apart C) (a : u ≤ A.full) (b : y ≤ B.full) (c : z ≤ C.full) :
    u ⊛ y ⊛ z = u ⊛ z ⊛ y := by
  rw [Cut.rmul_assoc a b c, Cut.rmul_assoc a c b, p.rmul_comm b c]

variable [BackAPI] [BackLocal] [W.Strict]
variable (a : V.Sound v h) (b : G.Sound v h) (x : Live v h X)

include a b x in
private theorem of_prism {d} (hp : Prism W.bmass (whole V G) (lhs V G) (rhs V G) d) :
    Prism len (V.obj*G.obj*X).full
      (fun g t => lhs V G g t ⊛ X.full)
      (fun g t => rhs V G g t ⊛ X.full)
      (d ⊛ X.full) := by
  have l := a.live.mul b.live
  have s (g t) : lhs V G g t ≤ (V.obj*G.obj).full :=
    Cut.rmul_le_full (a.le ..) le_rfl
  have u (g t) : rhs V G g t ≤ (V.obj*G.obj).full :=
    Cut.rmul_le_full le_rfl (b.le ..)
  refine ⟨Cut.rmul_le_full hp.le le_rfl, ?_, ?_, ?_, ?_⟩
  · rw [l.len_right x hp.le, l.len_eq hp.le,
      (l.mul x).len_full, mul_one]
    exact (div_le_iff₀ l.bmass_pos).mpr hp.cost
  · intro g
    rw [← Cut.inf_rmul (s ..) (u ..) le_rfl]
    exact Cut.rmul_mono (hp.left g) le_rfl
  · intro g
    rw [← Cut.inf_rmul (s ..) (u ..) le_rfl]
    exact Cut.rmul_mono (hp.right g) le_rfl
  · intro g
    rw [← Cut.inf_rmul (s ..) (u ..) le_rfl,
      ← Cut.inf_rmul hp.le (inf_le_left.trans (s ..)) le_rfl,
      l.len_right x (inf_le_left.trans hp.le), l.len_eq (inf_le_left.trans hp.le),
      (l.mul x).len_full, mul_one]
    exact (le_div_iff₀ l.bmass_pos).mpr (hp.meet g)

include a b x
variable {R : Reed W Λ ι} {R' : Reed W Λ κ}

private theorem lhs_weft (p : G.obj.Apart X) (r : R.On X) :
    weft (fun g t => lhs V G g t ⊛ X.full) δ R.s R.g
      (fun i => (V.obj*G.obj).full ⊛ R.cut i) =
      R.woven V δ ⊛ G.obj.full := by
  unfold weft Reed.woven
  rw [((a.live.mul x).lat_right b.live).fSup
    (fun i hi => Cut.rmul_le_full (a.le ..) (r i hi))]
  refine Finset.sup_congr rfl fun i hi => ?_
  dsimp only
  rw [lhs, Cut.exchange_rmul (Cut.rmul_le_full (a.le ..) le_rfl) (r i hi),
    shuffle p (a.le ..) le_rfl (r i hi)]

private theorem rhs_weft (r : R.On X) :
    weft (fun g t => rhs V G g t ⊛ X.full) σ R.s R.g
      (fun i => (V.obj*G.obj).full ⊛ R.cut i) =
      V.obj.full ⊛ R.woven G σ := by
  unfold weft Reed.woven
  rw [(a.live.lat_left (b.live.mul x)).fSup
    (fun i hi => Cut.rmul_le_full (b.le ..) (r i hi))]
  refine Finset.sup_congr rfl fun i hi => ?_
  dsimp only
  rw [rhs, Cut.exchange_rmul (Cut.rmul_le_full le_rfl (b.le ..)) (r i hi),
    Cut.rmul_assoc le_rfl (b.le ..) (r i hi)]

/-- Surrogate replacement. -/
public theorem replace [Zero Λ] [Infinite Λ] {c} (hp : Profile V G c)
    (p : G.obj.Apart X) (r : R.On X) (r' : R'.On X)
    {k} (hk : k ≤ X.full)
    (hs : R.woven G σ ⊓ R'.woven G σ ≤ G.obj.full ⊛ k) :
    gap (R.woven V δ ⊓ R'.woven V δ) (V.obj.full ⊛ k) ≤ tol := by
  obtain ⟨d,pd⟩ := hp.prism
  have l := a.live.mul b.live
  have ls (g t) : Strong v h (V.obj*G.obj) (lhs V G g t) :=
    (a.strong g t).rmul b.live.full
  have rs (g t) : Strong v h (V.obj*G.obj) (rhs V G g t) :=
    a.live.full.rmul (b.strong g t)
  have goal := surrogate W.blFrac_len_bot
    (hp.compat.map (l.lat_right x) (fun _ _ => rfl) (fun _ _ => rfl))
    (of_prism a b x pd)
    (l.stable x hp.compat.left ls hk)
    (l.stable x hp.compat.right rs hk)
    (s := R.s) (s' := R'.s) (g := R.g) (g' := R'.g)
    (X := fun i => (V.obj*G.obj).full ⊛ R.cut i)
    (X' := fun i => (V.obj*G.obj).full ⊛ R'.cut i)
    (fun i hi => l.stable x hp.compat.left ls (r i hi))
    (fun i hi => l.stable x hp.compat.right rs (r i hi))
    (fun i hi => l.stable x hp.compat.left ls (r' i hi))
    (fun i hi => l.stable x hp.compat.right rs (r' i hi))
    (by
      rw [rhs_weft a b x r, rhs_weft a b x r',
        ← Cut.rmul_inf le_rfl (r.woven_le b _) (r'.woven_le b _),
        ← Ob.full_rmul_full V.obj G.obj, Cut.rmul_assoc le_rfl le_rfl hk]
      exact Cut.rmul_mono le_rfl hs)
  rw [lhs_weft a b x p r, lhs_weft a b x p r', (l.mul x).len_full, mul_one,
    ← Ob.full_rmul_full V.obj G.obj, shuffle p le_rfl le_rfl hk,
    ← Cut.inf_rmul (r.woven_le a _) (r'.woven_le a _) le_rfl,
    (a.live.mul x).gap_right b.live (inf_le_left.trans (r.woven_le a _))
      (Cut.rmul_le_full le_rfl hk)] at goal
  exact goal

omit a b x

omit [BackAPI] [BackLocal] in
private theorem converge {L : Type*} [ValLat L] {x y z z' w : L} {r : ℝ}
    (hr : 1/10^82 ≤ r) (hx : len x ≤ 0.0013 * r) (hy : x ≤ y)
    (hz : 0.0009 * r ≤ len (x ⊓ z)) (hz' : 0.00081 * r ≤ len (x ⊓ z'))
    (hg : gap (z ⊓ z') w ≤ tol) :
    0.0001 * r ≤ len (y ⊓ w) := by
  let u := x ⊓ z ⊓ (x ⊓ z')
  have h : 0.00041 * r ≤ len u := by
    have hl : len (x ⊓ z ⊔ x ⊓ z') ≤ len x :=
      len_mono (sup_le inf_le_left inf_le_left)
    unfold u
    linarith [len_val (x ⊓ z) (x ⊓ z')]
  have hu : u ≤ z ⊓ z' := inf_le_inf inf_le_right inf_le_right
  have hu' : u ≤ y := inf_le_left.trans (inf_le_left.trans hy)
  have hg' := (gap_mono_left hu w).trans hg
  rw [gap, tol] at hg'
  exact le_trans (by linarith : _ ≤ len (u ⊓ w)) (len_mono (inf_le_inf_right w hu'))

include a
variable {xcut ycut crit : W.C.Back.Cut}

private theorem persist {c : ℝ} (r : R.On X)
    (hx : Strong v h X xcut) (hy : Strong v h Y ycut)
    (hc : crit ≤ V.obj.full)
    (he : c * len xcut ≤ len (crit ⊛ xcut ⊓ R.woven V δ)) :
    c * len (xcut ⊛ ycut) ≤
      len (crit ⊛ (xcut ⊛ ycut) ⊓ (R.extR Y).woven V δ) := by
  have hz := Cut.rmul_le_full hc hx.le
  rw [r.woven_extR a hx.toLive hy.toLive, ← Cut.rmul_assoc hc hx.le hy.le,
    Cut.rmul_inf_rmul hz hy.le (r.woven_le a _) le_rfl, inf_eq_left.mpr hy.le,
    hy.len_right (a.live.mul hx.toLive) (inf_le_left.trans hz),
    hy.len_right hx.toLive hx.le, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right he
  exact W.blFrac_len_bot ▸ len_mono (bot_le (a := ycut))

include b
variable [Zero Λ] [Infinite Λ]

/-- Two large intersections in a small common criterion, plus literal
surrogate inclusion, yield bracket fraction. -/
public theorem woven_hit {c} (hp : Profile V G c)
    (xy : X.Apart Y) (gx : G.obj.Apart X) (gy : G.obj.Apart Y)
    (hx : Strong v h X xcut) (hy : Strong v h Y ycut)
    (lx : 1/10^41 ≤ len xcut) (ly : 1/10^41 ≤ len ycut)
    (hc : crit ≤ V.obj.full) (lc : len crit ≤ 0.0013)
    (r : R.On X) (r' : R'.On Y)
    (low : 0.0009 * len xcut ≤ len (crit ⊛ xcut ⊓ R.woven V δ))
    (high : 0.00081 * len ycut ≤ len (crit ⊛ ycut ⊓ R'.woven V δ))
    {k} (hk : k ≤ (X*Y).full)
    (lit : R.woven G σ ⊛ Y.full ⊓ (R'.woven G σ ⊛ X.full) ≤ G.obj.full ⊛ k) :
    0.0001 * W.bmass (xcut ⊛ ycut) ≤ W.bmass (xcut ⊛ ycut ⊓ k) := by
  have s := hx.rmul hy
  have l := s.toLive
  have g := replace a b l hp (gx.mul_right gy) (r.extR Y) (R' := R'.extR X)
    (xy.eq ▸ r'.extR X) hk
    (by rwa [r.woven_extR b hx.toLive hy.toLive, r'.woven_extR b hy.toLive hx.toLive])
  have lb : 1/10^82 ≤ len (xcut ⊛ ycut) := by
    rw [hy.len_right hx.toLive hx.le]
    calc
      _ = 1/10^41 * (1/10^41) := by norm_num
      _ ≤ _ := mul_le_mul lx ly (by positivity) (le_trans (by positivity) lx)
  apply (div_le_div_iff_of_pos_right l.bmass_pos).mp
  rw [mul_div_assoc, ← l.len_eq s.le, ← l.len_eq (inf_le_left.trans s.le),
    ← a.live.len_left l (inf_le_left.trans s.le), Cut.rmul_inf le_rfl s.le hk]
  have bound : len (crit ⊛ (xcut ⊛ ycut)) ≤ 0.0013 * len (xcut ⊛ ycut) := by
    rw [s.len_right a.live hc]
    exact mul_le_mul_of_nonneg_right lc (le_trans (by positivity) lb)
  refine converge lb bound (Cut.rmul_mono hc le_rfl)
    (persist a r hx hy hc low) ?_ g
  rw [xy.rmul_comm hx.le hy.le]
  exact persist a r' hy hx hc high

end OAI.NumberTheory.BSD.RADCOM.Compare
