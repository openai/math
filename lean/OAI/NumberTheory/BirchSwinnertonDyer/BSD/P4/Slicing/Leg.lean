module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Displace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Track

/-!
# Single leg collision
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter BSD.Common

namespace BSD.P4.Slicing

open Interp

local notation "Ω" => AlgebraicClosure ℚ

attribute [local instance] Site.j_open

variable {I : Type} {S : Scene I} {W : Site}
variable {B : Stock W}

open BSD.P2

variable {G : GS ℚ}



open PowerSeries

namespace Patch

variable (P : Patch G)

/-- Coordinate series of formal variation. -/
def variationT (x : (ΩG G).pts Ω⟦X⟧) :=
  P.t (variation (σ := algebraMap ℚ Ω) x)

lemma variationT_add_const (x : (ΩG G).pts Ω⟦X⟧) (δ : (ΩG G).pts Ω) :
    P.variationT (x + (ΩG G).map (g := algebraMap Ω Ω⟦X⟧) C rfl δ) = P.variationT x := by
  unfold variationT
  let x' : G.pt (formal (algebraMap ℚ Ω)) := x
  let y : G.pt (formal (algebraMap ℚ Ω)) := G.map (f := algebraMap ℚ Ω) C rfl δ
  change P.t (variation (x' + y)) = _
  unfold y
  rw [map_add,variation_const,add_zero]

lemma variationT_good
    (x : (ΩG G).pts Ω⟦X⟧) (y : I → (ΩG G).pts Ω⟦X⟧)
    (h : S.arc.Tracks (ΩG G).space x y) (j : Fin P.d) :
    S.arc.Good (P.variationT x j) (fun i => P.variationT (y i) j) := by
  let q := algebraMap ℚ Ω
  let m := P.c.hom.bc q
  have := Sch.prop_bc (@IsOpenImmersion) P.c.hom inferInstance q
  let k (a : (ΩG G).pts Ω⟦X⟧) := variation (σ := q) (G := G) a
  let p (a : (ΩG G).pts Ω⟦X⟧) : (P.obj.bc q).pts Ω⟦X⟧ := P.toPatch (k a)

  let sub : (ΩG G).space.prod (ΩG G).space ⟶ (ΩG G).space :=
    { app _ z := @Sub.sub ((ΩG G).pt _) _ z.1 z.2
      naturality i e z := (map_sub ((ΩG G).map i e) _ _).symm }
  have eq (a) : m.app _ (p a) = (k a).val := P.val_toPatch (k a)
  have hp : S.arc.Tracks _ (p x) (fun i => p (y i)) := by
    apply Control.tracks_of_open m
    simp_rw [eq]
    exact (h.prod (S.tracks_arc (S.tracks_cc h))).map sub
  let u : P.obj.bc q ⟶ (GS.Ga Ω).space :=
    { app _ z := P.q z j
      naturality i e z := P.q_map i (by rw [← RingHom.comp_assoc,e]) z j }
  exact (Control.tracks_ga ..).mp (hp.map u)


/-- Law threshold at given absolute radius and bound. -/
def Threshold {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    (τ : ℚ →+* K) (Q : ℕ+ → G.pt τ → Prop) (s C ρ : ℝ) : Prop :=
  ∀ (n : ℕ+), 1 ≤ ‖((n : ℕ) : K)‖ →
    ∀ {r}, s ≤ r → ∀ (d : G.pt (DiskSeries.base τ r)),
      P.Bound ((n : ℕ) • series d) s C →
      ∀ z : K, ‖z‖ < ρ → Q n (delta z d)

lemma threshold {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
    {τ : ℚ →+* K} {Q : ℕ+ → G.pt τ → Prop} (law : P.Law τ Q) {s : ℝ} (hs : 0 < s) (C : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ s ∧ P.Threshold τ Q s C ρ := by
  obtain ⟨ε,hε,h⟩ := law
  obtain ⟨ρ,hρ,e,small⟩ := P.shrink (C := C) (σ := τ) hs hε
  exact ⟨ρ,hρ,e,fun n hn _ hr d hd => h n hn (e.trans hr) d (small _ hd)⟩

variable {v : AbsPlace} (A : World v)

lemma cross
    {τ : ℚ →+* A.K} {Q : ℕ+ → G.pt τ → Prop} {s C ρ : ℝ}
    (th : P.Threshold τ Q s C ρ)
    {n : ℕ+} (hn : 1 ≤ ‖((n : ℕ) : A.K)‖)
    {r : ℝ} (hr : s ≤ r) (d : (ΩG G).pt (A.disk r))

    {a : (ΩG G).pts Ω⟦X⟧} (hd : A.Realizes (ΩG G).space a ((n : ℕ) • d))
    (hb : ∀ j, DiskSeries.Bound (PowerSeries.map A.σ (P.variationT a j)) s C)
    {z : A.K} (hz : ‖z‖ < ρ)
    {hz' : ‖z‖ < r} {h0 : ‖(0 : A.K)‖ < r} {x y : (ΩG G).pts Ω}
    (hx : A.eval (ΩG G).space 0 h0 d = (ΩG G).map (g := A.σ) A.σ rfl x)
    (hy : A.eval (ΩG G).space z hz' d = (ΩG G).map (g := A.σ) A.σ rfl y) :
    Q n (G.map (f := algebraMap ℚ Ω) A.σ (Subsingleton.elim ..) (y - x)) := by
  have e : A.σ.comp (algebraMap ℚ Ω) = τ := Subsingleton.elim ..
  subst τ
  let τ := A.σ.comp (algebraMap ℚ Ω)
  let u : G.pt (DiskSeries.base τ r) := d
  rw [map_sub]
  have eq : G.map (f := algebraMap ℚ Ω) (g := τ) A.σ rfl y -
      G.map (f := algebraMap ℚ Ω) (g := τ) A.σ rfl x = delta z u := by
    rw [delta,AddMonoidHom.sub_apply]
    apply congrArg₂
    · exact hy.symm.trans (A.eval_eq_family _ _ _)
    · exact hx.symm.trans (A.eval_eq_family _ _ _)
  rw [eq]
  refine th n hn hr u ?_ z hz

  rw [← map_nsmul]
  have w : (PowerSeries.map A.σ).comp (formal (algebraMap ℚ Ω)) = formal τ :=
    Subsingleton.elim ..
  let a' : G.pt (formal (algebraMap ℚ Ω)) := a
  have t : series ((n : ℕ) • u) = variation (G.map _ w a') :=
    congrArg variation hd
  rw [t]
  intro j
  rw [← P.t_map _ (variation a') _ w (variation_map _ w a')]
  exact hb j

end Patch


variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsAlgClosed K]
variable [Algebra ℚ K]

@[instance_reducible]
def asWorld (test : TestField K) (σ : Ω →ₐ[ℚ] K)
    (v : AbsPlace) (hv : ∀ x, ‖σ x‖ = v.abs x) : World v :=
  ⟨K,test,σ.toRingHom,hv⟩

namespace Folio.Reel

variable {F : Folio S B} (R : F.Reel)
variable (t : Track G W) (P : Patch G)

/-- Focus bounds needed on each nib. -/
structure Small (i : I) (σ : Ω →ₐ[ℚ] K) (s C ρ H : ℝ) : Prop where
  touch (c j b) : ‖σ ((R.nib c j b).touch i)‖ < min ρ (Real.exp (-H))
  bound (c j b k) :
    DiskSeries.Bound (PowerSeries.map σ.toRingHom (P.variationT
      ((B.pen.forget ≫ t.f).onPts _ (R.arc (some i) c j b)) k)) s C

variable [G.IsSplitSemiAV]
variable {R t} {i : I} {p : Pole} {x z : W.U.pts Ω} {δ : G.pts Ω}

omit [CompleteSpace K] [IsAlgClosed K] in
lemma Small.translate {σ : Ω →ₐ[ℚ] K} {s C ρ H : ℝ} {P : Patch G}
    (h : R.Small t P i σ s C ρ H) :
    R.Small (t.translate δ) P i σ s C ρ H := by
  refine ⟨h.touch,fun c j b k => ?_⟩
  convert h.bound c j b k using 1
  congr 1
  exact congrFun (P.variationT_add_const _ δ) k


attribute [local instance] Track.pt_space

variable (T : DoubleTower B.pen t.sys) (st : R.Stage i p)
    (hi : F.Fits (some i) x z) (hx : t.f.onPts Ω x = 0) (hz : t.f.onPts Ω z = δ)

def leg : GBridge G δ :=
  t.bridge (B := (st.ready (splits t.solvable) (T := T)).blades hi) (along T)
    ((st.ready (splits t.solvable) (T := T)).anchors hi) hx hz

lemma leg_close (h0 : F.Fits none z z) (test : TestField K) {σ : Ω →ₐ[ℚ] K}
    (v : AbsPlace) (hv : ∀ a, ‖σ a‖ = v.abs a)
    {Q : ℕ+ → G.pts K → Prop} {s C ρ H : ℝ}
    (th : P.Threshold (algebraMap ℚ K) Q s C ρ)
    (small : R.Small t P i σ s C ρ H)
    (hρ : ρ ≤ s) (hs : s ≤ Real.exp (-p (.inl v)))
    {n : ℕ+} (hn : 1 ≤ ‖((n : ℕ) : K)‖) :
    (leg T st hi hx hz).Close σ v n H (Q n) := by
  have := pen_ok T
  intro u a ha
  change (F.tab T (some i) (some (.first u))).Index n at a
  let A := asWorld test σ v hv
  obtain ⟨b,L,hL⟩ := st.shoot (splits t.solvable) A a
  let w := σ ((R.nib (some (.first u)) a.base.base b).touch i)
  let β := cost p (Track.weight G) v n
  have hs' : s ≤ Real.exp (-β) := by
    unfold β cost; rw [level_eq _ _ _ A hn]; exact hs
  have hw : ‖w‖ < ρ ∧ ‖w‖ < Real.exp (-H) :=
    lt_min_iff.mp (small.touch ..)

  obtain ⟨k,hk,e⟩ := Shot.close h0 hi ha hL
    (hw.1.trans_le (hρ.trans hs')) hw.2.le
  refine ⟨k,hk,?_⟩
  change Q n (G.mapPts σ
    ((t.division (along T)).divPoint k - (t.division (along T)).divPoint a))
  rw [t.divPoint,t.divPoint]
  refine P.cross A th hn hs' L.y.1.2 ?_ (small.bound _ a.base.base b) hw.1
    (congrArg (fun z => z.1.2) hL.target) (congrArg (fun z => z.1.2) e)
  have hd := hL.realizes.map (B.pen.forget ≫ t.f)
  have he : (n : ℕ) • L.y.1.2 = (B.pen.forget ≫ t.f).app _ L.disk :=
    L.y.2.symm.trans (congrArg _ L.over)
  rw [he]; exact hd

end Folio.Reel


/-- Filter of nearby embeddings, agreement on finite sets. -/
def near (σ : Ω →ₐ[ℚ] K) : Filter (Ω →ₐ[ℚ] K) where
  sets := {U | ∃ t : Finset Ω, ∀ τ : Ω →ₐ[ℚ] K, (∀ x ∈ t, τ x = σ x) → τ ∈ U}
  univ_sets := ⟨∅,by intros; trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨t,h⟩ k
    exact ⟨t,fun τ hτ => k (h τ hτ)⟩
  inter_sets := by
    classical
    rintro _ _ ⟨t,h⟩ ⟨u,k⟩
    exact ⟨t ∪ u,fun τ e => ⟨h τ (fun _ hx => e _ (Finset.mem_union_left _ hx)),
      k τ (fun _ hx => e _ (Finset.mem_union_right _ hx))⟩⟩

omit [CompleteSpace K] [IsAlgClosed K] in
lemma near_eq (σ : Ω →ₐ[ℚ] K) (x : Ω) :
    ∀ᶠ τ in near σ, τ x = σ x :=
  ⟨{x},fun _ e => e _ (Finset.mem_singleton_self _)⟩

structure Lens (K : Type) [NontriviallyNormedField K] [Algebra ℚ K] (C : Camera I) where
  test : TestField K
  σ : I → Ω →ₐ[ℚ] K
  norm (i x) : ‖σ i x‖ = C.view i x

namespace Lens

variable {C : Camera I}
variable (f : Lens K C)


omit [CompleteSpace K] [IsAlgClosed K] in
lemma tiny {x : I → Ω} (hx : C.scene.scalar.Good 0 x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in C.base, ∀ᶠ τ in near (f.σ i), ‖τ (x i)‖ < ε := by
  filter_upwards [hx.1.eventually (gt_mem_nhds he)] with i hi
  filter_upwards [near_eq (f.σ i) (x i)] with τ h
  rw [h,f.norm]; simpa using hi

omit [CompleteSpace K] [IsAlgClosed K] in
lemma cost {P : Scene.Test I → Prop} (h : ∀ᶠ t in C.scene.cost, P t) :
    ∃ b : ℝ, ∀ᶠ i in C.base, ∀ᶠ τ in near (f.σ i),
      ∀ v : AbsPlace, (∀ a, ‖τ a‖ = v.abs a) → P ⟨i,v,Real.exp b⟩ := by
  obtain ⟨q,hq,e⟩ := C.scene.cost_iff.mp h
  obtain ⟨b,hb⟩ := Camera.focus hq
  refine ⟨b,?_⟩
  filter_upwards [hb,e] with i hi k
  obtain ⟨t,ht⟩ := hi
  exact ⟨t,fun τ e v hv => k v _ (Real.exp_le_exp.mpr (ht v fun x hx => by
    rw [← hv,e x hx,f.norm]))⟩

/-- Bounds required of a bridge at focus. -/
def Focus (Q : ℕ+ → G.pts K → Prop) (b H : ℝ)
    {δ : G.pts Ω} (i : I) (L : GBridge G δ) : Prop :=
  (C.mass → L.B.b.width ≤ b) ∧
  ∀ᶠ τ in near (f.σ i),

    ∀ v : AbsPlace, (∀ x, ‖τ x‖ = v.abs x) →
    L.B.b (.inl v) ≤ b ∧
    ∀ n : ℕ+, 1 ≤ ‖((n : ℕ) : K)‖ → L.Close τ v n H (Q n)

omit [IsAlgClosed K] in
lemma Focus.mono {f : Lens K C} {Q : ℕ+ → G.pts K → Prop} {b b' H : ℝ}
    {δ : G.pts Ω} {i : I} {L : GBridge G δ}
    (h : f.Focus Q b H i L) (hb : b ≤ b') : f.Focus Q b' H i L :=
  ⟨fun m => (h.1 m).trans hb,h.2.mono fun _ k v hv =>
    ⟨(k v hv).1.trans hb,(k v hv).2⟩⟩

attribute [local instance] Track.pt_space
variable [G.IsSplitSemiAV]

lemma leg (P : Patch G) (t : Track G W) {x : I → W.U.pts Ω} {z : W.U.pts Ω}
    (hz : t.f.onPts Ω z = 0) (hx : C.scene.scalar.Tracks W.U z x)
    {δ : I → G.pts Ω} (hδ : ∀ i, δ i = -(t.f.onPts Ω (x i))) :
    ∃ (M : ℕ) (b : ℝ), ∀ (H : ℝ) (Q : ℕ+ → G.pts K → Prop),
      P.Law (algebraMap ℚ K) Q →
      ∀ᶠ i in C.base, ∃ L : GBridge G (δ i),
        L.B.M = M ∧ L.B.D = Track.weight G ∧ f.Focus Q b H i L := by
  obtain ⟨B,F,h0,fit⟩ := exists_folio W z z hx
  obtain ⟨T⟩ := DoubleTower.exists B.pen t.sys
  have := pen_ok T
  obtain ⟨R⟩ := F.exists_reel

  obtain ⟨p,hp,st⟩ := R.exists_stage T
  obtain ⟨b,hb⟩ : ∃ b : ℝ, ∀ᶠ i in C.base, C.mass → (p i).width ≤ b := by
    by_cases m : C.mass
    · simpa [m] using Camera.width hp m
    · exact ⟨0,.of_forall fun _ k => (m k).elim⟩
  have cst := eventually_all.mpr fun c => eventually_all.mpr fun j =>
    eventually_all.mpr fun l => eventually_all.mpr fun k =>
      C.scene.arc_cost (P.variationT_good _ _
        ((R.nib c j l).tracks.map (B.pen.forget ≫ t.f)) k)
  obtain ⟨d,hd⟩ := f.cost ((C.scene.cost_profile hp).and cst)
  refine ⟨B.cap,max b d,fun H Q law => ?_⟩
  obtain ⟨ρ,hρ,hρ',th⟩ := P.threshold law
    (inv_pos.mpr (Real.exp_pos d)) (Real.exp d)
  have ht : ∀ᶠ i in C.base, ∀ᶠ τ in near (f.σ i),
      ∀ c j l, ‖τ ((R.nib c j l).touch i)‖ < min ρ (Real.exp (-H)) := by
    simp only [eventually_all]
    exact fun _ _ _ => f.tiny (R.nib ..).good (lt_min hρ (Real.exp_pos _))
  filter_upwards [fit,st,hb,hd,ht] with i hi hs hw hc ht
  let u := t.translate (δ i)
  have h1 : u.f.onPts Ω (x i) = 0 := by
    change t.f.onPts Ω _ + Track.konst _ _ = _
    rw [Track.konst_self,hδ]
    exact add_neg_cancel _

  have h2 : u.f.onPts Ω z = δ i := by
    change t.f.onPts Ω _ + Track.konst _ _ = _
    rw [Track.konst_self,hz]
    exact zero_add _
  obtain ⟨T'⟩ := DoubleTower.exists B.pen u.sys
  refine ⟨Folio.Reel.leg T' hs hi h1 h2,rfl,rfl,
    fun m => (hw m).trans (le_max_left ..), ?_⟩
  filter_upwards [hc,ht] with τ h k v hv
  have low : p i (.inl v) ≤ d := Real.exp_le_exp.mp (h v hv).1
  have low' : (Real.exp d)⁻¹ ≤ Real.exp (-p i (.inl v)) := by
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg low)
  have sm : R.Small t P i τ (Real.exp d)⁻¹ (Real.exp d) ρ H :=
    ⟨k,fun c j l a => (h v hv).2 c j l a (asWorld f.test τ v hv)⟩
  exact ⟨low.trans (le_max_right ..),fun _ hn =>
    Folio.Reel.leg_close P T' hs hi h1 h2 h0 f.test v hv th sm.translate hρ' low' hn⟩

end Lens
end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
