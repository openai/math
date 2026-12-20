module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Return.Signature
public import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Realization
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Freshness
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Defs
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Return.BuildMirror
import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Spans
import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.API
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorComp
import OAI.NumberTheory.BSD.RADCOM.Hub.Spect.Slicing

noncomputable section
/-!
## The shared-factor extension

Realize the carpet, including generation and spanning. Integrate the
comparison and get the mirror. Pass the weight bound (marked old
anchors span, cut count via mirror). Spectator hosts provided by
generation. Upgrade to a strong extension using freshness.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Split.Mirror
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.RADCOM.Log
open Cardinal hiding mk

variable {W V : Coh} [W.Strict] [V.Strict]
variable {B : W.C.Ob} {R : Retention B} {F : W.Map V}
variable {I : Type 1} {A : W.Anchors I}
variable {k : Cardinal.{1}}

/-- Number of cuts controlled by the mirror. -/
theorem cutSize (m : Mirror R A F) (x) :
    V.cutSize (image A F x) ≤ W.cutSize (A.bun x * B) := by
  rwₒ [Coh.cutSize, Coh.cutSize, eta_image, W.η.ob_mul]
  exact Cardinal.mk_le_of_injective
    (f := fun u => ⟨m.cut x u.val, m.limit u.property⟩)
    (fun u v e => Subtype.ext ((m.inj u.property v.property).mp (congrArg Subtype.val e)))

/-- New category generated on generic objects. -/
def Cover (A : W.Anchors I) (F : W.Map V) : Prop :=
  ∀ X : V.G.Ob, ∃ x, ∃ s : V.G.Slice,
    s.Valid ∧ s.host = fiber A F x ∧ s.obj = X

section
variable {P : Carpet (studio I)} (r : P.Realization V)

def Matched (A : W.Anchors I) (F : W.Map V) : Prop :=
  ∀ x, ∃ f, (f :ₒ image A F x ⟶ r.anchors.bun x) ∧ f.Iso

variable {r}

theorem matched_iso (e : Matched r A F) {x} (l : r.Link x) :
    ∃ f, (f :ₒ r.bun l ⟶ image A F x) ∧ f.Iso := by
  obtain ⟨f,hf,if'⟩ := e x
  rw [r.anchors_bun] at hf
  obtain ⟨g,hg,ig,-⟩ := r.alias_iso l (r.mark x)
  exact ⟨f.inv ⊚ g, by wt, by wt⟩

theorem matched_generic (e : Matched r A F) {x} (l : r.Link x) :
    ∃ f, (f :ₒ r.ob l ⟶ fiber A F x) ∧ f.Iso := by
  obtain ⟨f,hf,i⟩ := matched_iso e l
  rw [← r.eta, ← eta_image]
  exact ⟨V.η.arr f, by wt, by wt⟩

theorem cover_of (e : Matched r A F) (g : r.Generated) : Cover A F := by
  intro X
  obtain ⟨x,l,a,b,t,-,-,ht,it⟩ := g X
  obtain ⟨f,hf,i⟩ := matched_generic e l
  refine ⟨x, ⟨_, (r.ob l).sub b, _, f ⊚ (r.ob l).incl b, t ⊚ (r.ob l).cls a b⟩, ?_, rfl, rfl⟩
  constructor <;> dsimp <;> wt

end

theorem weight_of (h : R.Good) (m : Mirror R (palette W) F)
    {P : Carpet (studio {X // W.Bundle X})} {r : P.Realization V}
    (e : Matched r (palette W) F) (spans : r.Spans) (hk : ℵ₀ ≤ k) (w : W.Weight k) :
    V.Weight k := by
  obtain ⟨s,size,valid,ess⟩ := w.bundle
  apply spans.weight hk (fun i : s => F.c.ob i.val) size
  · rintro ⟨X,hX⟩
    have b := valid X hX
    exact (m.cutSize (spot b)).trans (w.cut (X * B) (b.mul h.anchor))
  · intro x
    obtain ⟨X,hX,g,hg,i⟩ := ess _ ((palette W).bundle x)
    obtain ⟨f,hf,j⟩ := matched_iso e (r.mark x)
    unfold image at hf
    refine ⟨r.mark x, ⟨X,hX⟩, F.c.arr g ⊚ f, ?_, by wt⟩
    dsimp
    wt

/-- Shared-factor extension, before the spectator test. -/
theorem extend [ComparisonTheory] [Carpet.RealizationTheory] [Freshness]
    [W.Metric] [W.G.FreeShape] [W.Trimmed] [W.Dense] [W.TensorCompat]
    (infPlaces : W.InfPlaces) (hk : ℵ₀ ≤ k) (w : W.Weight k) (h : R.Good) :
    ∃ (V : Coh) (_ : V.Core) (F : W.Strong V),
      Nonempty (Mirror R (palette W) F.toMap) ∧ Cover (palette W) F.toMap ∧ V.Weight k := by
  obtain ⟨P,ready,upper,next⟩ := h.integrate palette_covers
  obtain ⟨Z,s,metric,dense,_,shape,c,r,g,spans⟩ := Carpet.RealizationTheory.realize ready
  obtain ⟨F,⟨m⟩,e⟩ := next Z r.anchors r.view r.view_exact
  have := c upper
  have := Freshness.tilt (Freshness.push F infPlaces)
  let : Z.Core := { free := shape }
  let F' := F.asStrong infPlaces (fun _ b => m.slope h (spot b))
  exact ⟨Z, inferInstance, F', ⟨m⟩, cover_of e g, weight_of h m e spans hk w⟩

end OAI.NumberTheory.BSD.RADCOM.Split.Mirror

/-!
## Transport of the spectator test by the mirror

Consider an inequality at arbitrary cuts of a new spectator host.
Mirror them, i.e. view them inside the old system with the shared tail.
The slice formula commutes with mirroring, since the rectangle products
occurring in it have old left factors.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Split.Mirror
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.RADCOM.Log

variable {I : Type 1} {W V : Coh} [W.Strict] [V.Strict]
variable {B : W.C.Ob} {R : Retention B} {A : W.Anchors I} {F : W.Map V}
variable (m : Mirror R A F)
variable {x y z : Expr I} {n : ℕ}

structure Twins (x) (u v) : Prop where
  limit : u ≤ limitCut A F x
  eqn : m.cut x u = v

theorem twins {u} (hu : u ≤ limitCut A F x) : m.Twins x u (m.cut x u) := ⟨hu,rfl⟩

namespace Twins
variable {m} {u w : V.G.Cut} {v t : W.G.Cut}

theorem limit_old (h : m.Twins x u v) : v ≤ (A.host x * gen B).full := by
  rw [← h.eqn]
  exact m.limit h.limit

theorem length (h : m.Twins x u v) : len u = len v := by
  rw [← h.eqn]
  exact (m.len_cut h.limit).symm

theorem mono (h : m.Twins x u v) (k : m.Twins x w t) (le : u ≤ w) : v ≤ t := by
  rw [← h.eqn, ← k.eqn]
  exact m.mono k.limit le

theorem inf (h : m.Twins x u v) (k : m.Twins x w t) : m.Twins x (u ⊓ w) (v ⊓ t) :=
  ⟨inf_le_left.trans h.limit, by rw [m.inf h.limit k.limit, h.eqn, k.eqn]⟩

theorem sup (h : m.Twins x u v) (k : m.Twins x w t) : m.Twins x (u ⊔ w) (v ⊔ t) :=
  ⟨sup_le h.limit k.limit, by rw [m.sup h.limit k.limit, h.eqn, k.eqn]⟩

theorem left (h : m.Twins y u v) (x) :
    m.Twins (x*y) (limitCut A F x * u) (A.top x * v) :=
  ⟨limit_prod le_rfl h.limit, by rw [m.left _ h.limit, h.eqn]⟩

theorem mixed (h : m.Twins y u v) (k : t ≤ A.top x) :
    m.Twins (x*y) (F.g.cut t * u) (t * v) :=
  ⟨limit_prod (Mirror.limit_old F k) h.limit, by rw [m.mixed k h.limit, h.eqn]⟩

theorem fold (s : Finset (Fin n)) {f g}
    (h : m.Twins x u v) (k : ∀ j, m.Twins x (f j) (g j)) :
    m.Twins x (s.fold (· ⊓ ·) u f) (s.fold (· ⊓ ·) v g) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert j s hj ih =>
    rw [Finset.fold_insert hj, Finset.fold_insert hj]
    exact (k j).inf ih

end Twins

variable {D : W.G.Cut} {K K' : Fin n → W.G.Cut} {r : ℝ}

theorem twins_spect
    (hD : D ≤ A.top (x*y)) (hK : ∀ j, K j ≤ A.top x)
    {a a' b b' M M' Z Z'}
    (ha : m.Twins z a a') (hb : m.Twins z b b')
    (hM : m.Twins (y*z) M M') (hZ : ∀ j, m.Twins (y*z) (Z j) (Z' j)) :
    m.Twins (x*(y*z))
      (spectSlice (fiber A F x) (fiber A F y) (F.g.cut D) (F.g.cut ∘ K) a b M Z)
      (spectSlice (A.host x) (A.host y) D K a' b' M' Z') := by
  unfold spectSlice
  rw [← fiber_mul, ← A.host_mul]
  refine Twins.fold _ (Twins.inf ?_ (hM.left x)) fun j =>
    ((hb.left y).mixed (hK j)).sup ((hZ j).left x)
  rw [← mul_assoc]
  exact (hb.mixed hD).sup (ha.left (x*y))

include m

theorem spectOn
    (hD : D ≤ (A.host x * A.host y).full) (hK : ∀ j, K j ≤ (A.host x).full)
    (hK' : ∀ j, K' j ≤ (A.host x).full)
    (h : SpectOn (A.host x) (A.host y) D K K' r (A.host z * gen B)) :
    SpectOn (fiber A F x) (fiber A F y) (F.g.cut D) (F.g.cut ∘ K) (F.g.cut ∘ K')
      r (fiber A F z) := by
  rw [← A.host_mul] at hD
  intro a b ab b_le M Z la ub lz uz
  have ha := m.twins (ab.trans b_le)
  have hb := m.twins b_le
  have ha' := ha.left y
  have hb' := hb.left y
  have hM := m.twins (ub.trans hb'.limit)
  have hZ := fun j => m.twins ((uz j).trans hb'.limit)
  rw [(m.twins_spect hD hK ha hb hM hZ).length,
      (m.twins_spect hD hK' ha hb hM hZ).length, ha.length, hb.length]
  exact h _ _ (ha.mono hb ab) hb.limit_old _ _
    (ha'.mono hM la) (hM.mono hb' ub)
    (fun j => ha'.mono (hZ j) (lz j)) (fun j => (hZ j).mono hb' (uz j))

end OAI.NumberTheory.BSD.RADCOM.Split.Mirror

/-!
## Returning the retained lattice

Apply the saturated-system return property to any extension carrying a mirror.
First transport the mirror to the intermediate trim, using lifting of all
regular cuts. Thus may return directly from a mirrored extension. Only pin
two bundles and a small family of old cuts.
-/

namespace OAI.NumberTheory.BSD.RADCOM.Split.Mirror
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.RADCOM.Log

variable {I : Type 1} {W D V : Coh} [W.Core] [D.Core] [V.Core]
variable {B : W.C.Ob} {R : Retention B} {A : W.Anchors I}

section
variable (G : Strong D V) (F : Strong W D)

theorem limit_comp (A : W.Anchors I) (x) :
    G.g.cut (limitCut A F.toMap x) = limitCut A (G.comp F).toMap x :=
  G.g.cut_full (by wt)

theorem limit_outer {u x} (hu : u ≤ limitCut A F.toMap x) :
    G.g.cut u ≤ limitCut A (G.comp F).toMap x :=
  G.g.cut_le_fullT hu

theorem reg_outer {u x} (hu : D.Reg (image A F.toMap x) u) :
    V.Reg (image A (G.comp F).toMap x) (G.g.cut u) := G.reg hu

variable [D.Dense] [D.Trimmed] [G.Trim]

def trim (m : Mirror R A (G.comp F).toMap) : Mirror R A F.toMap where
  cut x u := m.cut x (G.g.cut u)
  limit hu := m.limit (limit_outer G F hu)
  inf hu hv := by rw [G.g.cut_infT hu hv, m.inf (limit_outer G F hu) (limit_outer G F hv)]
  sup hu hv := by rw [G.g.cut_sup, m.sup (limit_outer G F hu) (limit_outer G F hv)]
  len_cut hu := (m.len_cut (limit_outer G F hu)).trans (G.len_cut hu)
  keep hu := m.keep (reg_outer G F hu)
  surj {x _} hw := by
    obtain ⟨v,hv,rfl⟩ := m.surj hw
    obtain ⟨u,hu,rfl⟩ := G.liftReg (A := image A F.toMap x) hv
    exact ⟨u,hu,rfl⟩
  deg hu := (G.deg hu).symm.trans (m.deg (reg_outer G F hu))
  left x hu := by rw [G.g.cut_mul, limit_comp, m.left x (limit_outer G F hu)]
  right y hu := by rw [G.g.cut_mul, limit_comp, m.right y (limit_outer G F hu)]
  old hw := m.old hw
end

/-- Return through a mirrored extension; now no trim in sight. -/
theorem direct {H : Strong W V} (m : Mirror R A H.toMap) (hr : Returns H)
    {p : Strong W W → Prop} (hp : W.near.Eventually p) :
    ∃ (D : Coh) (_ : D.Core) (F : Strong W D) (K : Strong D W),
      Nonempty (Mirror R A F.toMap) ∧ p (K.comp F) := by
  obtain ⟨D,_,_,_,r,he⟩ := hr hp
  refine ⟨D,inferInstance,r.up,r.back,⟨trim r.via r.up ?_⟩,?_⟩
  · rw [r.out.eq]; exact m
  · rw [r.roundtrip_eq.eq]; exact he

section
variable {F : Strong W D} (m : Mirror R A F.toMap) (K : Strong D W)
variable {x y : Expr I} {w : W.G.Cut}

def send (x) (w) := K.g.cut (m.lift x w)

theorem back (hx : (K.comp F).c.ob (A.bun x) = A.bun x) :
    R.Back (A.bun x) (m.send K x) where
  reg hw := by
    rw [← hx]
    exact K.reg (m.reg_lift hw)
  deg hw := by
    conv_lhs => rw [← hx]
    exact (K.deg (m.reg_lift hw)).trans (m.lift_deg hw)
  length hw := (K.len_cut (limit_reg (m.reg_lift hw))).trans (m.lift_len hw)
  sup hw hz := by unfold send; rw [m.lift_sup hw hz, K.g.cut_sup]
  inf hw hz := by
    unfold send
    rw [m.lift_inf hw hz,
      K.g.cut_infT (limit_reg (m.reg_lift hw)) (limit_reg (m.reg_lift hz))]

theorem send_old (hw : W.Reg (A.bun x) w) (e : (K.comp F).g.cut w = w) :
    m.send K x (w * (gen B).full) = w := by
  rw [send, m.lift_old hw]
  exact e

theorem send_top (hx : (K.comp F).c.ob (A.bun x) = A.bun x) :
    K.g.cut (limitCut A F.toMap x) = A.top x := by
  rw [limit_comp, limitCut, ← eta_image, image, hx]

theorem send_right (hy : (K.comp F).c.ob (A.bun y) = A.bun y) (hw : R.Keep (A.bun x) w) :
    m.send K (x*y) (gcyl B (A.bun x) (A.bun y) w) = m.send K x w * A.top y := by
  unfold send
  rw [m.lift_right y hw, K.g.cut_mul, send_top K hy]

theorem send_left (hx : (K.comp F).c.ob (A.bun x) = A.bun x) (hw : R.Keep (A.bun y) w) :
    m.send K (x*y) (A.top x * w) = A.top x * m.send K y w := by
  unfold send
  rw [m.lift_left x hw, K.g.cut_mul, send_top K hx]

end

theorem pair {H : Strong W V} (m : Mirror R A H.toMap) (hr : Returns H)
    (x y : Expr I) {J : Type} (old : J → W.G.Cut)
    (ho : ∀ i, W.Reg (A.bun x * A.bun y) (old i)) :
    ∃ f g, R.Back (A.bun x) f ∧ R.Back (A.bun x * A.bun y) g ∧
      (∀ i, g (old i * (gen B).full) = old i) ∧
      (∀ w, R.Keep (A.bun x) w →
        g (gcyl B (A.bun x) (A.bun y) w) = f w * A.top y) ∧
      (x = y → ∀ w, R.Keep (A.bun x) w → g (A.top x * w) = A.top x * f w) := by
  have hall : W.near.Eventually fun E => ∀ i, E.g.cut (old i) = old i :=
    W.near_forall (fun _ => W.near_g_cut _)
  obtain ⟨_,_,_,K,⟨r⟩,hx,hy,hxy,hold⟩ := m.direct hr ((W.near_c_ob (A.bun x)).and
    ((W.near_c_ob (A.bun y)).and ((W.near_c_ob (A.bun (x*y))).and hall)))
  rw [← A.bun_mul] at ho ⊢
  refine ⟨_, _, r.back K hx, r.back K hxy, fun i => r.send_old K (ho i) (hold i),
    fun _ => r.send_right K hy, ?_⟩
  rintro rfl
  exact fun _ => r.send_left K hx

/-- Return the retained cuts through any mirrored extension satisfying
the saturated return condition. -/
theorem returns {H : Strong W V} (m : Mirror R (palette W) H.toMap)
    (hr : Returns H) : R.Returns := by
  intro X Y hX hY _ old ho
  obtain ⟨f,g,hf,hg,h,hr',hl⟩ := m.pair hr (spot hX) (spot hY) old ho
  exact ⟨f,g,hf,hg,h,hr',by rintro rfl; exact hl rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Split.Mirror

/-! ## Putting it together -/

namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.RADCOM.Log Mirror
variable {W V : Coh} [W.Core] [V.Core] {B : W.C.Ob} {R : Retention B}
variable {F : Strong W V}

theorem spect_at {I : Type 1} {A : W.Anchors I} (m : Mirror R A F.toMap)
    (cover : Cover A F.toMap) (x y : Expr I) : F.SpectAt (A.host x) (A.host y) := by
  intro n D K K' r h
  refine spectBound_of_on_slice ?_ ?_ ?_ (Set.range (fiber A F.toMap)) ?_ ?_
  · rwₒ [← F.g.ob_mul]
    exact F.g.cut_le_fullT h.d_le
  · exact fun j => F.g.cut_le_fullT (h.k_le j)
  · exact fun j => F.g.cut_le_fullT (h.k'_le j)
  · intro X
    obtain ⟨z,s,v,e,p⟩ := cover X
    exact ⟨s,v,⟨z,e.symm⟩,p⟩
  · rintro _ ⟨z,rfl⟩
    exact m.spectOn h.d_le h.k_le h.k'_le (h.on _)

public theorem retentionTheory [ComparisonTheory] [Carpet.RealizationTheory] [Freshness] :
    RetentionTheory where
  returnsRetained W _ _ _ _ _ _ h := by
    have p : W.InfPlaces := InfPlaces.of_infinite W.place (fun _ _ => W.coprime)
    obtain ⟨k,s⟩ := Monster.some (W := W)
    obtain ⟨V,_,F,⟨m⟩,cover,w⟩ := extend p s.infinite s.weight h
    have spec : F.Spect := fun _ _ a b => spect_at m cover (spot a) (spot b)
    exact m.returns (s.returns F spec w)

end OAI.NumberTheory.BSD.RADCOM.Split
