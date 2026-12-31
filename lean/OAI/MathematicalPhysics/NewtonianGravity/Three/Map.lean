module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Estimates
import OAI.MathematicalPhysics.NewtonianGravity.Nonlinear
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticChains

/-!
# A category of changes of coordinates in families of local analytic germs

For §§CF–CH. In this category, maps are bounded germs in neighborhoods of a set `S`.
To compose with germs on another set `T`, a map needs to land there, including
not only sending neighborhood germs to neighborhood germs, but also a compactness
requirement. We express this via ultrafilter
limit points for the center values; this conveniently also lets us track the scale of
errors in composition even when `T` is not compact.

In particular we get:
* `LGEnd l S`, an endomorphism monoid.
* `LMap.Near ε f g`, a congruence (analytic error `O(ε)`).
* Products of varying length for near-identity maps.

All spaces for the main API can be taken real Banach.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter Topology Asymptotics

variable {ι κ E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    {l : Filter ι} {u : Filter κ} {S : Set E} {T : Set F} {U : Set G} {ρ : κ → ι}

/-- A map on families of local germs. -/
@[ext]
structure LMap [cE : CompleteSpace E] [cF : CompleteSpace F]
    (l : Filter ι) (S : Set E) (T : Set F) where
  toG : LGerm l S F
  est : GEst 1 toG
  lands : ∀ x ∈ S, Lands (toG.rep · x) l T

abbrev LGEnd (l : Filter ι) (S : Set E) := LMap l S S

namespace LMap

abbrev Rep (f : LMap l S T) (φ : ι → E → F) := f.toG.Rep φ
abbrev rep (f : LMap l S T) := f.toG.rep

theorem rep_ok (f : LMap l S T) : f.Rep f.rep :=
  f.toG.rep_ok

/-- The two maps agree to within an analytic error `O(ε)`. -/
def Near (ε : ι → ℝ) (f g : LMap l S T) : Prop := GEst ε (f.toG - g.toG)

/-- Landing with moving inputs. -/
theorem Rep.lands {f : LMap l S T} {φ} (hf : f.Rep φ)
    (e : Tendsto ρ u l) {a : κ → E} (ha : Lands a u S) :
    Lands (fun i => φ (ρ i) (a i)) u T := by
  intro v hv
  obtain ⟨x, hx, ha⟩ := ha v hv
  have hρ := e.mono_left hv
  obtain ⟨y, hy, ht⟩ := f.lands x hx (v.map ρ) hρ
  refine ⟨y, hy, Tendsto.congr' (((hρ.prodMk ha).mono_right
    (ADom.prod_le_local hx)).eventually hf.rep_eq) ?_⟩
  have hd : Tendsto (fun z => f.rep z.1 z.2 - f.rep z.1 x) (l ×ˢ 𝓝 x) (𝓝 0) := by
    rw [← near_const]
    exact (isLittleO_one_iff ℝ).mp (f.est x hx).littleO
  have hd' := hd.comp (hρ.prodMk ha)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hd'.add (tendsto_map'_iff.mp ht)

theorem into (f : LMap l S T) : f.toG.Into id (.local l T) := by
  refine tendsto_iSup.mpr fun x => tendsto_iSup.mpr fun hx => ?_
  have ha := Lands.of_tendsto (tendsto_snd (f := l)) hx
  exact (f.rep_ok.lands tendsto_fst ha).tendsto_local tendsto_fst

/-- Transfer eventual statements through a representative. -/
theorem Rep.tendsto {f : LMap l S T} {P} (hp : f.Rep P) :
    Tendsto (fun z => (z.1, P z.1 z.2)) (ADom.local l S).filter (ADom.local l T).filter :=
  (hp.into_iff (ρ := id)).mp f.into

end LMap

namespace AGerm

/-- Precompose data with a map. -/
def pre (a : LGerm l T G) (f : LMap l S T) : LGerm l S G :=
  a.pull id f.toG f.into

omit [CompleteSpace G] in
theorem Rep.pre {a : LGerm l T G} {φ} (ha : a.Rep φ)
    {f : LMap l S T} {ψ} (hf : f.Rep ψ) :
    (a.pre f).Rep (fun i => φ i ∘ ψ i) :=
  ha.pull hf f.into

end AGerm

omit [CompleteSpace G] in
theorem GEst.pre {a : LGerm l T G} {ε} (ha : GEst ε a) (f : LMap l S T) :
    GEst ε (a.pre f) :=
  ha.pull f.est f.rep_ok f.lands f.into

omit [CompleteSpace G] in
theorem Cal.Est.pre {a : LGerm l T G} {s : Cal.Scale l} {p}
    (ha : Cal.Est s p a) (f : LMap l S T) :
    Cal.Est s p (a.pre f) :=
  ha.gest.pre f

omit [CompleteSpace G] in
theorem LocEst.pre {w} {f : ι → F → G} (h : LocEst l T w f)
    {a : LMap l S T} {φ} (ha : a.Rep φ) :
    LocEst l S w (fun i => f i ∘ φ i) :=
  h.comp (a.est.loc ha) fun _ hx =>
    ha.lands tendsto_id (Lands.of_tendsto tendsto_const_nhds hx)

omit [CompleteSpace E] [CompleteSpace F] in
/-- Prove landing at the centers using any representative. -/
theorem AGerm.Rep.to_lands {a : LGerm l S F} {φ} (h : a.Rep φ)
    (hφ : ∀ x ∈ S, Lands (φ · x) l T) :
    ∀ x ∈ S, Lands (a.rep · x) l T :=
  fun x hx => (hφ x hx).congr <|
    (ADom.tendsto_local_mk hx).eventually (h.rep_eq.mono fun _ => Eq.symm)

namespace LMap

def comp (g : LMap l T U) (f : LMap l S T) : LMap l S U where
  toG := g.toG.pre f
  est := g.est.pre f
  lands := (g.rep_ok.pre f.rep_ok).to_lands fun x hx => g.rep_ok.lands tendsto_id (f.lands x hx)

def reidx (h : Tendsto ρ u l) (f : LMap l S T) : LMap u S T where
  toG := f.toG.reidx h
  est := by exact f.est.reidx h
  lands := (f.rep_ok.reidx h).to_lands fun x hx => (f.lands x hx).comp h

def pair (f : LMap l S T) (g : LMap l S U) : LMap l S (T ×ˢ U) where
  toG := f.toG.pair g.toG
  est := by exact f.est.pair g.est
  lands := (f.rep_ok.pair g.rep_ok).to_lands fun x hx => (f.lands x hx).prodMk (g.lands x hx)

def ident (l : Filter ι) (S : Set E) : LMap l S S where
  toG := .ident _
  est := by exact GEst.ident
  lands := AGerm.ident_rep.to_lands fun _ hx => .of_tendsto tendsto_const_nhds hx

instance : Mul (LMap l S S) := ⟨comp⟩
instance : One (LMap l S S) := ⟨ident l S⟩

variable {f f' : LMap l S T} {g g' : LMap l T U} {φ φ' : ι → E → F} {ψ : ι → F → G}

theorem Rep.eq {f f' : LMap l S T} {φ φ' : ι → E → F} (hf : f.Rep φ) (hf' : f'.Rep φ')
    (e : ∀ᶠ z in (ADom.local l S).filter, φ z.1 z.2 = φ' z.1 z.2) :
    f = f' :=
  LMap.ext (AGerm.Rep.eq hf hf' e)

theorem Rep.eq' (hf : f.Rep φ) (hf' : f'.Rep φ) : f = f' :=
  hf.eq hf' (.of_forall fun _ => rfl)

theorem Rep.comp (hg : g.Rep ψ) (hf : f.Rep φ) :
    (g.comp f).Rep (fun i => ψ i ∘ φ i) :=
  hg.pre hf

theorem Rep.reidx (h : Tendsto ρ u l) (hf : f.Rep φ) :
    (f.reidx h).Rep (φ ∘ ρ) :=
  AGerm.Rep.reidx h hf

theorem Rep.pair {g : LMap l S U} {ψ} (hf : f.Rep φ) (hg : g.Rep ψ) :
    (f.pair g).Rep (fun i x => (φ i x, ψ i x)) :=
  AGerm.Rep.pair hf hg

theorem ident_rep : (ident l S).Rep (fun _ => id) :=
  AGerm.ident_rep

theorem one_rep : (1 : LMap l S S).Rep (fun _ => id) :=
  ident_rep

theorem Rep.mul {g f : LMap l S S} {ψ φ} (hg : g.Rep ψ) (hf : f.Rep φ) :
    (g * f).Rep (fun i => ψ i ∘ φ i) :=
  hg.comp hf

theorem comp_assoc {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {V : Set H} (h : LMap l U V) (g : LMap l T U) (f : LMap l S T) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ((h.rep_ok.comp g.rep_ok).comp f.rep_ok).eq' (h.rep_ok.comp (g.rep_ok.comp f.rep_ok))

theorem ident_comp (f : LMap l S T) : (ident l T).comp f = f :=
  (ident_rep.comp f.rep_ok).eq' f.rep_ok

theorem comp_ident (f : LMap l S T) : f.comp (ident l S) = f :=
  (f.rep_ok.comp ident_rep).eq' f.rep_ok

instance : Monoid (LMap l S S) where
  mul_assoc := comp_assoc
  one_mul := ident_comp
  mul_one := comp_ident

theorem reidx_comp (h : Tendsto ρ u l) (g : LMap l T U) (f : LMap l S T) :
    (g.comp f).reidx h = (g.reidx h).comp (f.reidx h) :=
  ((g.rep_ok.comp f.rep_ok).reidx h).eq' ((g.rep_ok.reidx h).comp (f.rep_ok.reidx h))

theorem reidx_ident (h : Tendsto ρ u l) : (ident l S).reidx h = ident u S :=
  (ident_rep.reidx h).eq' ident_rep

def reidxHom (h : Tendsto ρ u l) : LGEnd l S →* LGEnd u S where
  toFun := reidx h
  map_one' := reidx_ident h
  map_mul' := reidx_comp h

theorem reidxHom_apply (h : Tendsto ρ u l) (f : LGEnd l S) :
    reidxHom h f = f.reidx h := rfl

def const (y : F) (hy : y ∈ T) : LMap l S T where
  toG := .const fun _ => y
  est := by exact GEst.const_fixed y
  lands := (AGerm.const_rep _).to_lands fun _ _ => .of_tendsto tendsto_const_nhds hy

theorem const_rep (y : F) (hy : y ∈ T) :
    (const (l := l) (S := S) y hy).Rep (fun _ _ => y) :=
  AGerm.const_rep _

def fixed (f : E → F) (hf : ∀ x ∈ S, AnalyticAt ℝ f x) (hm : Set.MapsTo f S T) :
    LMap l S T where
  toG := .ofFun (fun _ => f) (by
    apply ADom.eventually_local.mpr
    intro x hx
    exact tendsto_snd.eventually (hf x hx).eventually_analyticAt)
  est := by
    exact (AGerm.ofFun_rep ..).gest fun x hx => AEst.fixed (hf x hx) tendsto_const_nhds
  lands := (AGerm.ofFun_rep ..).to_lands fun _ hx => .of_tendsto tendsto_const_nhds (hm hx)

theorem fixed_rep (f : E → F) (hf : ∀ x ∈ S, AnalyticAt ℝ f x) (hm : Set.MapsTo f S T) :
    (fixed (l := l) f hf hm).Rep (fun _ => f) :=
  rfl

def fst : LMap l (S ×ˢ T) S :=
  fixed Prod.fst (fun _ _ => analyticAt_fst) (fun _ hx => hx.1)

def snd : LMap l (S ×ˢ T) T :=
  fixed Prod.snd (fun _ _ => analyticAt_snd) (fun _ hx => hx.2)

theorem fst_rep :
    (fst (l := l) (S := S) (T := T)).Rep (fun _ => Prod.fst) :=
  fixed_rep ..

theorem snd_rep :
    (snd (l := l) (S := S) (T := T)).Rep (fun _ => Prod.snd) :=
  fixed_rep ..

theorem Rep.tendsto_pair {f : LMap l S T} {φ} (hf : f.Rep φ) :
    Tendsto (fun z => (z.1, φ z.1 z.2.1, φ z.1 z.2.2))
      (ADom.local l (S ×ˢ S)).filter (ADom.local l (T ×ˢ T)).filter := by
  have h := ((hf.comp LMap.fst_rep).pair (hf.comp LMap.snd_rep)).tendsto
  exact h

def ofGEst [FiniteDimensional ℝ F] (a : LGerm l S F) (h : GEst 1 a) :
    LMap l S (Set.univ : Set F) where
  toG := a
  est := h
  lands := fun _ hx => Lands.of_bound (h.isBigO hx)

variable {ε ε' : ι → ℝ}

theorem Near.gest (h : Near ε f f') : GEst ε (f.toG - f'.toG) := h

theorem Near.refl (ε : ι → ℝ) (f : LMap l S T) : Near ε f f := by
  rw [Near, sub_self]
  exact GEst.zero

theorem Near.symm (h : Near ε f f') : Near ε f' f := by
  simpa only [Near, neg_sub] using h.gest.neg

theorem Near.trans {f''} (h : Near ε f f') (h' : Near ε f' f'') : Near ε f f'' := by
  simpa only [Near, sub_add_sub_cancel] using h.gest.add h'.gest

theorem Near.mono (h : Near ε f f') (he : ε =O[l] ε') : Near ε' f f' :=
  h.gest.mono he

theorem Near.reidx (h : Near ε f f') (hu : Tendsto ρ u l) :
    Near (ε ∘ ρ) (f.reidx hu) (f'.reidx hu) := by
  have h' := h.gest.reidx hu
  rw [AGerm.reidx_sub] at h'
  exact h'

private theorem alt (ε w : ι → ℝ) (v : Ultrafilter ι) :
    ε =o[(v : Filter ι)] w ∨ w =O[(v : Filter ι)] ε := by
  refine or_iff_not_imp_left.mpr ?_
  rw [isLittleO_iff]
  intro h
  push Not at h
  obtain ⟨c, hc, h⟩ := h
  exact isBigO_iff.mpr ⟨_, h.mono fun _ hi => (le_inv_mul_iff₀ hc).mpr hi.le⟩

omit [CompleteSpace G] in
theorem Near.pre_sub (h : Near ε f f') {a : LGerm l T G} {w}
    (ha : GEst w a) : GEst (w * ε) (a.pre f - a.pre f') := by
  refine ((a.rep_ok.pre f.rep_ok).sub (a.rep_ok.pre f'.rep_ok)).gest fun x hx =>
    AEst.ultra fun v hv => ?_
  -- At each ultrafilter we can assume vanishing error:
  -- otherwise the bound is already trivial there.
  rcases alt ε 1 v with he | he
  · have hout := LocEst.move ha (tendsto_id'.mpr hv) ((f'.lands x hx).filter_mono hv)
    have hd := h.gest.aest (f.rep_ok.sub f'.rep_ok) hx
    simpa only [Pi.one_apply, div_one] using!
      hout.mov.comp_sub ((f'.est x hx).filter_mono hv).mov (hd.filter_mono hv) he
  · have hw := (isBigO_refl w _).mul he
    simp only [Pi.one_apply, mul_one] at hw
    exact ((((ha.pre f).aest (a.rep_ok.pre f.rep_ok) hx).sub
      ((ha.pre f').aest (a.rep_ok.pre f'.rep_ok) hx)).filter_mono hv).mono hw

theorem Near.comp (hg : Near ε g g') (hf : Near ε f f') :
    Near ε (g.comp f) (g'.comp f') := by
  apply Near.trans (f' := g'.comp f)
  · have h := hg.gest.pre f
    change GEst ε (AGerm.pullL f.into (g.toG - g'.toG)) at h
    rw [map_sub] at h
    exact h
  · have h := hf.pre_sub g'.est
    rw [one_mul] at h
    exact h

theorem Near.mul {f f' g g' : LMap l S S} (hf : Near ε f f') (hg : Near ε g g') :
    Near ε (f * g) (f' * g') :=
  hf.comp hg

def nearCon (ε : ι → ℝ) : Con (LGEnd l S) where
  r := Near ε
  iseqv := ⟨Near.refl ε, fun h => h.symm, fun h => h.trans⟩
  mul' := Near.mul

theorem Near.reidx_one {f : LGEnd l S} (hf : Near ε f 1) (h : Tendsto ρ u l) :
    Near (ε ∘ ρ) (f.reidx h) 1 := by
  rw [← show (1 : LGEnd l S).reidx h = 1 from reidx_ident h]
  exact hf.reidx h

/-- Perturbing a map representative by vanishing error. -/
theorem exists_near {f : LMap l S T} {φ ψ} (hf : f.Rep φ)
    (h : LocEst l S ε (fun i y => ψ i y - φ i y))
    (he : Tendsto ε l (𝓝 0)) :
    ∃ g : LMap l S T, g.Rep ψ ∧ Near ε g f := by
  have hb : LocEst l S 1 ψ := by
    intro x hx
    have hn := (h x hx).mono ((Asymptotics.isLittleO_one_iff ℝ).mpr he).isBigO
    exact (f.est.aest hf hx).sub_in hn
  have hr := hb.safe_rep
  refine ⟨⟨_, hr.gest hb, hr.to_lands ?_⟩, hr, (hr.sub hf).gest h⟩
  intro x hx
  exact (hf.lands tendsto_id (.of_tendsto tendsto_const_nhds hx)).offset
    ((h x hx).isBigO.trans_tendsto he)

end LMap

end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Finite gluing of local families

Splitting the index set into finitely many fibers, estimates, local germs
and local maps can be glued back from the fibers.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter
open scoped Topology

variable {ι α E F : Type} {l : Filter ι}

/-- Restrict the index filter to one fiber. -/
def part (l : Filter ι) (c : ι → α) (a : α) : Filter ι :=
  l ⊓ 𝓟 {i | c i = a}

theorem tendsto_part (c : ι → α) (a : α) : Tendsto id (part l c a) l :=
  tendsto_id.mono_left inf_le_left

theorem part_iff {c : ι → α} {a : α} {P : ι → Prop} :
    (∀ᶠ i in part l c a, P i) ↔ ∀ᶠ i in l, c i = a → P i :=
  eventually_inf_principal

theorem part_eq {c : ι → α} {a : α} : ∀ᶠ i in part l c a, c i = a :=
  part_iff.mpr (.of_forall fun _ => id)

variable [Finite α] (c : ι → α)

theorem of_parts {P : ι → Prop} (h : ∀ a, ∀ᶠ i in part l c a, P i) : ∀ᶠ i in l, P i :=
  (eventually_all.mpr fun a => part_iff.mp (h a)).mono fun i hi => hi (c i) rfl

theorem local_of_parts [TopologicalSpace E] {S : Set E} {P : ι × E → Prop}
    (h : ∀ a, ∀ᶠ z in (ADom.local (part l c a) S).filter, P z) :
    ∀ᶠ z in (ADom.local l S).filter, P z := by
  simp only [ADom.eventually_local] at h ⊢
  intro x hx
  apply of_parts (fun z => c z.1)
  intro a
  have eq : (part l c a) ×ˢ 𝓝 x = part (l ×ˢ 𝓝 x) (fun z => c z.1) a := by
    change comap Prod.fst (l ⊓ _) ⊓ comap Prod.snd (𝓝 x) = _
    rw [comap_inf, inf_right_comm, comap_principal]; rfl
  rw [← eq]
  exact h a x hx

theorem ultra_part (u : Ultrafilter ι) (hu : (u : Filter ι) ≤ l) :
    ∃ a, (u : Filter ι) ≤ part l c a := by
  have e : ∃ a, ∀ᶠ i in (u : Filter ι), c i = a := by
    by_contra! h
    obtain ⟨i, hi⟩ := (eventually_all.mpr h).exists
    exact hi _ rfl
  obtain ⟨a, h⟩ := e
  exact ⟨a, le_inf hu (le_principal_iff.mpr h)⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {T : Set F}

theorem aest_of_parts {x r f w}
    (h : ∀ a, AEst (E := E) (F := F) (part l c a) x r f w) :
    AEst l x r f w := by
  refine ⟨of_parts c (fun a => (h a).pos), ?_⟩
  choose d hd C hC hb using fun a => (h a).bound
  cases isEmpty_or_nonempty α
  · exact ⟨1, one_pos, 1, one_pos, .of_forall fun i => isEmptyElim (c i)⟩
  let := Fintype.ofFinite α
  obtain ⟨b, _, db⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  obtain ⟨e, _, Ce⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
  refine ⟨_, hd b, _, hC e, of_parts c fun a => ?_⟩
  filter_upwards [(h a).pos, hb a] with i hp bound
  exact (bound.shrink (mul_le_mul_of_nonneg_right (db a (Finset.mem_univ a)) hp.le)).mono
    (mul_le_mul_of_nonneg_right (Ce a (Finset.mem_univ a)) (abs_nonneg _))

namespace AGerm

theorem rep_of_parts {x : LGerm l S F} {X}
    (h : ∀ a, (x.reidx (tendsto_part c a)).Rep X) : x.Rep X :=
  x.rep_ok.congr (local_of_parts c fun a =>
    (x.rep_ok.reidx (tendsto_part c a)).eventually (h a))

theorem eq_of_parts {x y : LGerm l S F}
    (h : ∀ a, x.reidx (tendsto_part c a) = y.reidx (tendsto_part c a)) : x = y := by
  refine x.rep_ok.eq y.rep_ok (local_of_parts c fun a => ?_)
  exact (x.rep_ok.reidx (tendsto_part c a)).eventually (by
    rw [h a]; exact y.rep_ok.reidx (tendsto_part c a))

theorem glue_parts (f : (a : α) → LGerm (part l c a) S F) :
    ∃ x : LGerm l S F, ∀ a, x.reidx (tendsto_part c a) = f a := by
  let X (i) := (f (c i)).rep i
  have h (a) : (f a).Rep X :=
    (f a).rep_ok.congr ((ADom.tendsto_local_fst.eventually part_eq).mono
      fun z e => congrArg (fun b => (f b).rep z.1 z.2) e.symm)
  have ha : (ADom.local l S).Analytic X := local_of_parts c fun a => (h a).analytic
  exact ⟨ofFun X ha, fun a => ((ofFun_rep X ha).reidx (tendsto_part c a)).eq
    (h a) (.of_forall fun _ => rfl)⟩

end AGerm

theorem GEst.of_parts {w} {x : LGerm l S F}
    (h : ∀ a, GEst w (x.reidx (tendsto_part c a))) : GEst w x :=
  fun _ hy => aest_of_parts c fun a =>
    (h a).aest (x.rep_ok.reidx (tendsto_part c a)) hy

variable [CompleteSpace E] [CompleteSpace F]

namespace LMap

theorem glue_parts (f : (a : α) → LMap (part l c a) S T) :
    ∃ x : LMap l S T, ∀ a, x.reidx (tendsto_part c a) = f a := by
  obtain ⟨x, h⟩ := AGerm.glue_parts c fun a => (f a).toG
  have he : GEst 1 x := GEst.of_parts c fun a => (h a).symm ▸ (f a).est
  refine ⟨⟨x, he, ?_⟩, fun a => LMap.ext (h a)⟩
  intro y hy u hu
  obtain ⟨a, ha⟩ := ultra_part c u hu
  obtain ⟨z, hz, hl⟩ := (f a).lands y hy u ha
  have r := x.rep_ok.reidx (tendsto_part c a)
  rw [h a] at r
  exact ⟨z, hz, hl.congr' (((ADom.tendsto_local_mk hy).eventually r.rep_eq).filter_mono ha)⟩

theorem Near.of_parts {w} {x y : LMap l S T}
    (h : ∀ a, Near w (x.reidx (tendsto_part c a)) (y.reidx (tendsto_part c a))) :
    Near w x y := by
  refine GEst.of_parts c fun a => ?_
  rw [AGerm.reidx_sub]
  exact h a

end LMap
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Products in local families

For §§CG–CH many maps in our analytic-germ category are composed; the
composition is nonstandard in that its length too may vary.

`vprod n f`: compose factors `f`, over a widened family (length `n`).
Order convention: factor 0 happens last (products written as in math).

The formulation uses an auxiliary germ, here called a tape, holding
all suffix products, satisfying the recurrence equation in germs.
Like the product itself, the tape must be a bounded analytic germ and
"land" in the domain set. Its representatives will indeed be given
by actual compositions of representatives, locally eventually *uniformly*
in all suffixes. This also implies uniqueness.

`Short n ε f` says the factor displacements from identity are `O(ε)`
and `nε → 0`. Under this hypothesis we get existence of a tape,
near identity to order `nε`. Similarly if two products have their
factors differing to order `δ`, the products differ to order `nδ`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter Topology

variable {ι κ E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {l : Filter ι} {u : Filter κ} {S : Set E} {T : Set F} {ρ : κ → ι}
    {J K : ι → Type}

/-- Pick a single column of a widened family. -/
theorem tendsto_widen_pick (k : ∀ i, J i) :
    Tendsto (fun i => ⟨i, k i⟩) l (widen l J) :=
  tendsto_widen_iff.mpr tendsto_id

/-- Change the column index. -/
theorem tendsto_widen_cols (k : ∀ i, K i → J i) :
    Tendsto (fun z => ⟨z.1, k z.1 z.2⟩) (widen l K) (widen l J) :=
  tendsto_widen_iff.mpr tendsto_widen_fst

abbrev widenFin (l : Filter ι) (n : ι → ℕ) := widen l (fun i => Fin (n i))

namespace LMap

abbrev pick (k : ∀ i, J i) (f : LMap (widen l J) S T) : LMap l S T :=
  f.reidx (tendsto_widen_pick k)

abbrev cols (k : ∀ i, K i → J i) (f : LMap (widen l J) S T) : LMap (widen l K) S T :=
  f.reidx (tendsto_widen_cols k)

abbrev widenReidx (h : Tendsto ρ u l) (f : LMap (widen l J) S T) :
    LMap (widen u fun i => J (ρ i)) S T :=
  f.reidx (tendsto_widen_map h)

structure IsTape (n : ι → ℕ) (f : LGEnd (widenFin l n) S)
    (p : LGEnd (widenFin l fun i => n i + 1) S) : Prop where
  last : p.pick (fun _ => Fin.last _) = 1
  step : p.cols (fun _ => Fin.castSucc) = f * p.cols (fun _ => Fin.succ)

/-- A product has good suffix behavior. -/
def Taped (n : ι → ℕ) (f : LGEnd (widenFin l n) S) : Prop :=
  ∃ p, IsTape n f p

open Classical in
def tape (n : ι → ℕ) (f : LGEnd (widenFin l n) S) : LGEnd (widenFin l fun i => n i + 1) S :=
  if h : Taped n f then Classical.choose h else 1

/-- Product `f₀ * ... * f_{n-1}`. Factor zero happens last.
Use under `Taped`, e.g. `Short`. -/
def vprod (n : ι → ℕ) (f : LGEnd (widenFin l n) S) : LGEnd l S :=
  (tape n f).pick (fun _ => 0)

structure Short (n : ι → ℕ) (ε : ι → ℝ) (f : LGEnd (widenFin l n) S) : Prop where
  near : Near (ε ∘ Sigma.fst) f 1
  small : Tendsto (fun i => n i * ε i) l (𝓝 0)

variable {n : ι → ℕ} {f g : LGEnd (widenFin l n) S}
    {p q : LGEnd (widenFin l fun i => n i + 1) S}
    {ε ε' δ : ι → ℝ}

theorem Taped.isTape (h : Taped n f) : IsTape n f (tape n f) := by
  rw [tape, dite_eq_left h]
  exact Classical.choose_spec h

theorem IsTape.taped (hp : IsTape n f p) : Taped n f :=
  ⟨_, hp⟩

theorem Rep.pick {f : LMap (widen l J) S T} {φ} (hf : f.Rep φ) (k : ∀ i, J i) :
    (f.pick k).Rep (fun i => φ ⟨i, k i⟩) :=
  hf.reidx _

theorem Rep.cols {f : LMap (widen l J) S T} {φ} (hf : f.Rep φ) (k : ∀ i, K i → J i) :
    (f.cols k).Rep (fun z => φ ⟨z.1, k z.1 z.2⟩) :=
  hf.reidx _

theorem IsTape.runs (hp : IsTape n f p) {φ ψ}
    (hf : f.Rep φ) (hq : p.Rep ψ) :
    ∀ᶠ z in (ADom.local l S).filter,
      ψ ⟨z.1, Fin.last _⟩ z.2 = z.2 ∧
      ∀ j : Fin (n z.1), ψ ⟨z.1, j.castSucc⟩ z.2 = φ ⟨z.1, j⟩ (ψ ⟨z.1, j.succ⟩ z.2) := by
  have hl := hq.pick (fun _ => Fin.last _)
  have hs := hq.cols (fun _ => Fin.castSucc)
  rw [hp.last] at hl
  rw [hp.step] at hs
  exact (hl.eventually one_rep).and
    (ADom.eventually_local_widen.mp (hs.eventually (hf.mul (hq.cols _))))

section
variable {X : Type} {m : ℕ} (φ : Fin m → X → X)

private def cut (j : Fin (m + 1)) : X → X :=
  ((List.ofFn φ : List (Function.End X)).drop j.val).prod

private theorem cut_last : cut φ (Fin.last m) = id := by
  unfold cut
  rw [List.drop_eq_nil_of_le (by simp), List.prod_nil]
  rfl

private theorem cut_step (j : Fin m) :
    cut φ j.castSucc = φ j ∘ cut φ j.succ := by
  unfold cut
  rw [List.drop_eq_getElem_cons (by simp), List.prod_cons, List.getElem_ofFn]
  rfl

private def cuts (ψ : (Σ i, Fin (n i)) → X → X) (z : Σ i, Fin (n i + 1)) : X → X :=
  cut (fun j => ψ ⟨z.1, j⟩) z.2

end

private theorem IsTape.rep_cuts (hp : IsTape n f p) {φ} (hf : f.Rep φ) : p.Rep (cuts φ) := by
  refine p.rep_ok.congr (ADom.eventually_local_widen.mpr ?_)
  filter_upwards [hp.runs hf p.rep_ok] with z h j
  change p.rep ⟨z.1, j⟩ z.2 = cut _ j z.2
  induction j using Fin.reverseInduction with
  | last => rw [cut_last]; exact h.1
  | cast i ih => rw [cut_step, h.2 i, ih]; rfl

theorem IsTape.rep (hp : IsTape n f p) {φ} (hf : f.Rep φ) :
    p.Rep (fun z =>
      (((List.ofFn fun j => φ ⟨z.1, j⟩ : List (Function.End E)).drop z.2.val).prod)) :=
  hp.rep_cuts hf

theorem Taped.vprod_rep (h : Taped n f) {φ} (hf : f.Rep φ) :
    (vprod n f).Rep (fun i => (List.ofFn fun j => φ ⟨i, j⟩ : List (Function.End E)).prod) :=
  h.isTape.rep hf |>.reidx _

theorem IsTape.unique (hp : IsTape n f p) (hq : IsTape n f q) : p = q :=
  (hp.rep f.rep_ok).eq' (hq.rep f.rep_ok)

theorem IsTape.vprod_eq (hp : IsTape n f p) :
    vprod n f = p.pick (fun _ => 0) := by
  unfold vprod
  rw [hp.taped.isTape.unique hp]

private theorem of_cuts {φ} (hf : f.Rep φ) (hp : p.Rep (cuts φ)) : IsTape n f p where
  last := (hp.pick _).eq one_rep (.of_forall fun _ => congrFun (cut_last _) _)
  step := (hp.cols _).eq (hf.mul (hp.cols _)) (.of_forall fun _ => congrFun (cut_step ..) _)

theorem IsTape.reidx (hp : IsTape n f p) (h : Tendsto ρ u l) :
    IsTape (n ∘ ρ) (f.widenReidx (ρ := ρ) h) (p.widenReidx (ρ := ρ) h) :=
  of_cuts (f.rep_ok.reidx _) ((hp.rep_cuts f.rep_ok).reidx _)

theorem Taped.reidx (hf : Taped n f) (h : Tendsto ρ u l) :
    Taped (n ∘ ρ) (f.widenReidx (ρ := ρ) h) :=
  (hf.isTape.reidx h).taped

theorem Taped.reidx_vprod (hf : Taped n f) (h : Tendsto ρ u l) :
    (vprod n f).reidx h = vprod (n ∘ ρ) (f.widenReidx (ρ := ρ) h) :=
  ((hf.vprod_rep f.rep_ok).reidx h).eq' ((hf.reidx h).vprod_rep (f.rep_ok.reidx _))

theorem Short.reidx (hf : Short n ε f) (h : Tendsto ρ u l) :
    Short (n ∘ ρ) (ε ∘ ρ) (f.widenReidx (ρ := ρ) h) :=
  ⟨hf.near.reidx_one (tendsto_widen_map h), hf.small.comp h⟩

theorem Short.replace (hf : Short n ε f) (h : Near (δ ∘ Sigma.fst) g f)
    (hd : δ =O[l] ε) :
    Short n ε g :=
  ⟨(h.mono (hd.comp_tendsto tendsto_widen_fst)).trans hf.near, hf.small⟩

/-! ### Existence and error bounds -/

-- To use the chain estimate, read factors in reverse order.
section
variable {X : Type} {m : ℕ} (φ : Fin m → X → X)

private def chronological (k : ℕ) : X → X :=
  if h : k < m then φ (Fin.rev ⟨k, h⟩) else id

private theorem cut_chain (j : Fin (m + 1)) :
    cut φ j = chain (chronological φ) j.rev.val := by
  induction j using Fin.reverseInduction with
  | last => rw [cut_last, Fin.rev_last]; rfl
  | cast j ih =>
    rw [cut_step, ih, Fin.rev_succ, Fin.rev_castSucc]
    funext x
    rw [Fin.val_succ, chain_succ]
    have : chronological φ j.rev.val = φ j := by
      simp only [chronological, dite_eq_left j.rev.isLt, Fin.eta, Fin.rev_rev]
    rw [this]
    rfl

end

omit [CompleteSpace E] in
private theorem cut_bound {m : ℕ} {φ ψ : Fin m → E → E} {x : E} {r e d : ℝ}
    (hr : 0 < r) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hf : ∀ i, ABound r (fun y => φ i y - y) x e)
    (hg : ∀ i, ABound r (fun y => ψ i y - y) x e)
    (hfg : ∀ i, ABound r (fun y => φ i y - ψ i y) x d)
    (hs : m * e ≤ r / 16)
    (j : Fin (m + 1)) :
    ABound (r / 2) (fun y => cut φ j y - cut ψ j y) x (2 * (m * d)) := by
  simp only [cut_chain]
  have hm : j.rev.val ≤ m := Nat.lt_succ_iff.mp j.rev.isLt
  have hs' {c : ℝ} (hc : 0 ≤ c) : ∑ _i ∈ Finset.range j.rev.val, c ≤ m * c := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hc
  refine (ABound.chain_sub (δ := fun _ => d) hr ?_ ?_ ?_ ((hs' he).trans hs)).mono
    (mul_le_mul_of_nonneg_left (hs' hd) zero_le_two)
  · intro i hi
    simpa only [chronological, dite_eq_left (hi.trans_le hm)] using hf _
  · intro i hi
    simpa only [chronological, dite_eq_left (hi.trans_le hm)] using hg _
  · intro i hi
    simpa only [chronological, dite_eq_left (hi.trans_le hm)] using hfg _

private theorem near_bound (h : Near (δ ∘ Sigma.fst) f g) {φ ψ}
    (hf : f.Rep φ) (hg : g.Rep ψ) {x : E} (hx : x ∈ S) :
    ∃ r > 0, ∃ C > 0, ∀ᶠ i in l, ∀ j,
      ABound r (fun y => φ ⟨i, j⟩ y - ψ ⟨i, j⟩ y) x (C * |δ i|) := by
  simpa only [Pi.one_apply, mul_one, eventually_widen, Function.comp_apply] using
    (h.gest.aest (hf.sub hg) hx).bound

private theorem Short.cost (hf : Short n ε f) (C : ℝ) :
    Tendsto (fun i => n i * (C * |ε i|)) l (𝓝 0) := by
  simpa only [abs_mul, Nat.abs_cast, abs_zero, mul_zero, mul_left_comm C] using
    hf.small.abs.const_mul C

private theorem cuts_est
    (hf : Short n ε f) (hg : Short n ε' g) (h : Near (δ ∘ Sigma.fst) f g)
    {φ ψ} (hφ : f.Rep φ) (hψ : g.Rep ψ) {x : E} (hx : x ∈ S) :
    AEst (widenFin l fun i => n i + 1) (fun _ => x) 1
      (fun z y => cuts φ z y - cuts ψ z y)
      (fun z => n z.1 * δ z.1) := by
  obtain ⟨s, hs, A, hA, ha⟩ := near_bound hf.near hφ one_rep hx
  obtain ⟨t, ht, B, hB, hb⟩ := near_bound hg.near hψ one_rep hx
  obtain ⟨u, hu, C, hC, hc⟩ := near_bound h hφ hψ hx
  let r := min (min s t) u
  have hr := lt_min (lt_min hs ht) hu
  have hr16 : 0 < r / 16 := by positivity
  have hsmall : ∀ᶠ i in l, n i * (A * |ε i| + B * |ε' i|) ≤ r / 16 := by
    simpa only [mul_add] using
      ((hf.cost A).add (hg.cost B)).eventually (ge_mem_nhds (by simpa using hr16))
  refine ⟨.of_forall fun _ => zero_lt_one, r / 2, half_pos hr, 2 * C, mul_pos zero_lt_two hC,
    eventually_widen.mpr ?_⟩
  filter_upwards [ha, hb, hc, hsmall] with i ha' hb' hc' hs' j
  have ha0 : 0 ≤ A * |ε i| := mul_nonneg hA.le (abs_nonneg _)
  have hb0 : 0 ≤ B * |ε' i| := mul_nonneg hB.le (abs_nonneg _)
  rw [Pi.one_apply, mul_one, abs_mul, Nat.abs_cast, mul_assoc, mul_left_comm C]
  unfold cuts
  exact cut_bound hr (add_nonneg ha0 hb0) (mul_nonneg hC.le (abs_nonneg _))
    (fun k => ((ha' k).mono (le_add_of_nonneg_right hb0)).shrink
      ((min_le_left ..).trans (min_le_left ..)))
    (fun k => ((hb' k).mono (le_add_of_nonneg_left ha0)).shrink
      ((min_le_left ..).trans (min_le_right ..)))
    (fun k => (hc' k).shrink (min_le_right ..)) hs' j

private theorem cut_id {X : Type} {m : ℕ} (j : Fin (m + 1)) :
    cut (fun _ : Fin m => id) j = @id X := by
  induction j using Fin.reverseInduction with
  | last => rw [cut_last]
  | cast i ih => rw [cut_step, ih]; rfl

private theorem short_exists (hf : Short n ε f) :
    ∃ p, IsTape n f p ∧ Near (fun z => n z.1 * ε z.1) p 1 := by
  have h1 : Short (S := S) (l := l) n ε 1 := ⟨.refl _ _, hf.small⟩
  have hh (x : E) (hx : x ∈ S) :
      AEst (widenFin l fun i => n i + 1) (fun _ => x) 1
        (fun z y => cuts f.rep z y - id y) (fun z => n z.1 * ε z.1) := by
    simpa only [cuts, cut_id] using cuts_est hf h1 hf.near f.rep_ok one_rep hx
  obtain ⟨p, hr, hn⟩ := exists_near one_rep hh (hf.small.comp tendsto_widen_fst)
  exact ⟨p, of_cuts f.rep_ok hr, hn⟩

theorem Short.taped (hf : Short n ε f) : Taped n f := by
  obtain ⟨p, h, _⟩ := short_exists hf
  exact h.taped

theorem Short.near_tape_one (hf : Short n ε f) :
    Near (fun z => n z.1 * ε z.1) (tape n f) 1 := by
  obtain ⟨p, h, hn⟩ := short_exists hf
  rw [hf.taped.isTape.unique h]
  exact hn

theorem Short.near_vprod_one (hf : Short n ε f) :
    Near (fun i => n i * ε i) (vprod n f) 1 :=
  hf.near_tape_one.reidx_one (tendsto_widen_pick _)

theorem Short.near_tape (hf : Short n ε f) (hg : Short n ε' g)
    (h : Near (δ ∘ Sigma.fst) f g) :
    Near (fun z => n z.1 * δ z.1) (tape n f) (tape n g) :=
  ((hf.taped.isTape.rep_cuts f.rep_ok).sub
    (hg.taped.isTape.rep_cuts g.rep_ok)).gest (fun _ => cuts_est hf hg h f.rep_ok g.rep_ok)

theorem Short.near_vprod (hf : Short n ε f) (hg : Short n ε' g)
    (h : Near (δ ∘ Sigma.fst) f g) :
    Near (fun i => n i * δ i) (vprod n f) (vprod n g) :=
  (hf.near_tape hg h).reidx (tendsto_widen_pick _)

theorem Short.cols {m : ι → ℕ} (hf : Short n ε f)
    (k : ∀ i, Fin (m i) → Fin (n i)) (hm : ∀ᶠ i in l, m i ≤ n i) :
    Short m ε (f.cols k) := by
  refine ⟨hf.near.reidx_one (tendsto_widen_cols k), ?_⟩
  apply squeeze_zero_norm' ?_ (show Tendsto (fun i => ‖n i * ε i‖) l (𝓝 0) from
    tendsto_zero_iff_norm_tendsto_zero.mp hf.small)
  filter_upwards [hm] with i hi
  simp only [norm_mul, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (norm_nonneg _)

theorem Short.vprod_cons {f : LGEnd (widenFin l fun i => n i + 1) S}
    (hf : Short (fun i => n i + 1) ε f) :
    vprod (fun i => n i + 1) f =
      f.pick (fun _ => 0) * vprod n (f.cols fun _ => Fin.succ) := by
  have hm := (hf.cols (fun _ => Fin.succ)
    (.of_forall fun _ => Nat.le_succ _)).taped.vprod_rep (f.rep_ok.cols _)
  apply (hf.taped.vprod_rep f.rep_ok).eq ((f.rep_ok.pick _).mul hm)
  refine .of_forall fun _ => ?_
  rw [List.ofFn_succ, List.prod_cons]
  rfl

theorem Short.vprod_bookend {f : LGEnd (widenFin l fun i => n i + 2) S}
    (hf : Short (fun i => n i + 2) ε f) :
    vprod (fun i => n i + 2) f =
      f.pick (fun _ => 0) * vprod n (f.cols fun _ j => j.succ.castSucc) *
        f.pick (fun _ => Fin.last _) := by
  have hm := (hf.cols (m := n) (fun _ j => j.succ.castSucc)
    (.of_forall fun _ => Nat.le_add_right ..)).taped.vprod_rep (f.rep_ok.cols _)
  apply (hf.taped.vprod_rep f.rep_ok).eq (((f.rep_ok.pick _).mul hm).mul (f.rep_ok.pick _))
  refine .of_forall fun _ => ?_
  rw [List.ofFn_succ', List.prod_concat, List.ofFn_succ, List.prod_cons]
  rfl

end LMap
end OAI.MathematicalPhysics.NewtonianGravity.Three
