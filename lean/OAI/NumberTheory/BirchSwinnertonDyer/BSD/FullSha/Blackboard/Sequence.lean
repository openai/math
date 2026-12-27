module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Joint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UltraRing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Sketch.Pins.Locus

/-!
# Limits of points with coordinates
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard

open Filter CategoryTheory AlgebraicGeometry Common Common.Ultra

abbrev horizon : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
lemma horizon_le : horizon ≤ atTop := Ultrafilter.of_le _

abbrev Horizon (A : ℕ → Type) [∀ k, CommRing (A k)] := UProd horizon A

abbrev skyline {A : ℕ → Type} [∀ k, CommRing (A k)] :
    (∀ k, A k) →+* Horizon A := Ultra.mk _ A


namespace Sketch

variable {O R S : Type} [CommRing O] [CommRing R] [CommRing S]
    {i : O →+* R} {i' : O →+* S} {n g : ℕ} {M : Sketch O n}


open Limits in
lemma closed_reflect {X Y : Sch O} (f : X ⟶ Y)
    [IsClosedImmersion f.scheme.left]
    (p : R →+* S) (hp : Function.Injective p) (h : p.comp i = i')
    (y : Y.pt i) (x : X.pt i') (hx : f.app _ x = Y.map p h y) :
    ∃ z : X.pt i, f.app i z = y := by
  let s := pullback.snd f.scheme.left (Y.probe y)
  have e : X.probe x ≫ f.scheme.left = spMap p ≫ Y.probe y := by
    rw [← Sch.probe_app,hx,Sch.probe_map]
  have : IsIso s := iso_of_closed_joint (fun _ : Unit => p)
    (fun _ _ he => hp (he ())) s (fun _ => ⟨_,pullback.lift_snd _ _ e⟩)
  let z := inv s ≫ pullback.fst _ _
  have hz : z ≫ f.scheme.left = Y.probe y := by
    rw [show z = _ from rfl, Category.assoc,pullback.condition]
    exact IsIso.inv_hom_id_assoc s _
  have w : z ≫ X.scheme.hom = spMap i := by
    rw [← Over.w f.scheme, ← Category.assoc,hz,Sch.probe_over]
  obtain ⟨u,hu⟩ := Sch.exists_probe_of_over z w
  refine ⟨u,Y.probe_injective ?_⟩
  rwa [Sch.probe_app,hu]


lemma descend
    (p : R →+* S) (hp : Function.Injective p) (h : p.comp i = i')
    (x : M.G.pt i') (a : Fin n → R)
    (hx : M.Coords x (p ∘ a)) (hu : ∃ j, IsUnit (a j)) :
    ∃ z, M.G.map p h z = x ∧ M.Coords z a := by
  obtain ⟨j,hj⟩ := hu
  have span : Ideal.span (Set.range a) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨_,rfl⟩) hj
  have c := PS.Point.coords_mkPts a span
  have e := hx.ps.unique (c.map p)
  obtain ⟨z,hz⟩ := closed_reflect M.σ p hp h (.mkPts a span) x e
  change M.ps z = _ at hz
  refine ⟨z,M.ps_injective (by beta_reduce; rw [ps_map,hz,e]),?_⟩
  rwa [Coords,hz]


variable {A T : ℕ → Type} [∀ k, CommRing (A k)] [∀ k, CommRing (T k)]
    {b : ∀ k, O →+* A k} {c : ∀ k, O →+* T k}
    [∀ k, IsLocalRing (A k)] [∀ k, IsLocalRing (T k)]

omit [∀ k, IsLocalRing (A k)] in
lemma bundle_inj : Function.Injective (fun (x : M.G.pt (RingHom.pi b)) k =>
    M.G.map (g := b k) (Pi.evalRingHom A k) rfl x) :=
  M.G.space.pi_injective b


def bundle (x : ∀ k, M.G.pt (b k)) : M.G.pt (RingHom.pi b) :=
  (M.G.pi_surjective_local b x).choose

lemma bundle_eval (x : ∀ k, M.G.pt (b k)) (k : ℕ) :
    M.G.map (g := b k) (Pi.evalRingHom A k) rfl (bundle x) = x k :=
  congrFun (M.G.pi_surjective_local b x).choose_spec k

lemma bundle_add (x y : ∀ k, M.G.pt (b k)) :
    bundle (fun k => x k + y k) = bundle x + bundle y := by
  apply bundle_inj
  funext k
  beta_reduce
  rw [bundle_eval,map_add,bundle_eval,bundle_eval]

lemma Pins.bundle_at (P : M.Pins g) (b : ∀ k, O →+* A k) (j : Fin P.r) :
    bundle (fun k => P.atPt (b k) j) = P.atPt _ j := by
  apply bundle_inj
  funext k
  beta_reduce
  rw [bundle_eval,map_atPt]


lemma bundle_coords {x : ∀ k, M.G.pt (b k)} {a : ∀ k, Fin n → A k}
    (h : ∀ k, M.Coords (x k) (a k)) :
    M.Coords (bundle x) (fun j k => a k j) := by
  let v (j : Fin n) (k : ℕ) := a k j
  choose i hi using fun k => (h k).exists_unit
  let d (j : Fin n) (k : ℕ) : A k := if j = i k then ↑((hi k).unit⁻¹) else 0
  have hd : ∑ j, d j * v j = 1 := by
    funext k
    simp [d,v,ite_mul]
  have span : Ideal.span (Set.range v) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hd]
    exact Ideal.sum_mem _ fun _ _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_,rfl⟩)
  have c := PS.Point.coords_mkPts _ span
  have e : M.ps (bundle x) = .mkPts v span := by
    apply (PS O (Fin n)).pi_injective b
    funext k
    change (M.ps (bundle x)).map _ = _
    rw [← ps_map _ _ (i' := b k) rfl,bundle_eval]
    exact (h k).ps.unique (c.map (Pi.evalRingHom A k))
  rwa [Coords,e]


lemma bundle_open (V : M.G.space.OpenSub) [IsNoetherianRing O]
    {x : ∀ k, M.G.pt (b k)} (h : ∀ k, V.contains (x k)) :
    V.contains (bundle x) := by
  have := QuasiCompact.compactSpace_of_compactSpace M.G.space.scheme.hom
  have : IsNoetherian M.G.space.scheme.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian M.G.space.scheme.hom }
  have := V.ι.scheme.left.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  obtain ⟨y,hy⟩ := V.obj.pi_surjective_local b (fun k => ⟨_,h k⟩)
  have e : bundle x = y.val := by
    apply bundle_inj
    funext k
    beta_reduce
    rw [bundle_eval]
    exact congrArg Subtype.val (congrFun hy k).symm
  exact e.symm ▸ y.property


def vista (x : ∀ k, M.G.pt (b k)) : M.G.pt (base horizon b) :=
  M.G.map (g := base horizon b) skyline rfl (bundle x)


lemma vista_coords {x : ∀ k, M.G.pt (b k)} {a : ∀ k, Fin n → A k}
    (h : ∀ k, M.Coords (x k) (a k)) :
    M.Coords (vista x) (fun j => skyline fun k => a k j) :=
  (bundle_coords h).map skyline rfl


lemma vista_add (x y : ∀ k, M.G.pt (b k)) :
    vista (fun k => x k + y k) = vista x + vista y := by
  unfold vista; rw [bundle_add,map_add]


lemma map_vista (f : ∀ k, A k →+* T k) (h : ∀ k, (f k).comp (b k) = c k)
    (x : ∀ k, M.G.pt (b k)) :
    M.G.map _ (map_base horizon f h) (vista x) =
      vista (fun k => M.G.map _ (h k) (x k)) := by
  choose a ha using fun k => M.exists_coords (x k)
  have hl := (vista_coords ha).map _ (map_base horizon f h)
  simp only [Function.comp_def, skyline, map_mk] at hl
  exact hl.unique (vista_coords fun k => (ha k).map _ (h k))


lemma coords_of_vista {x : ∀ k, M.G.pt (b k)} {a : ∀ k, Fin n → A k}
    (ha : M.Coords (vista x) (fun j => skyline fun k => a k j)) :
    ∀ᶠ k in horizon, M.Coords (x k) (a k) := by
  choose v hv using fun k => M.exists_coords (x k)
  obtain ⟨z,hz,e⟩ := (vista_coords hv).assoc ha
  obtain ⟨w,rfl⟩ := mk_surj z
  have he (j) : ∀ᶠ k in horizon, a k j = w k * v k j := by
    have := congrFun e j
    simp only [Pi.smul_apply,smul_eq_mul,skyline, ← map_mul] at this
    exact (mk_eq _).mp this
  filter_upwards [(mk_unit _).mp hz,eventually_all.mpr he] with k hk eq
  rw [show a k = w k • v k from funext eq]
  exact (hv k).smul hk


lemma vista_zero (b : ∀ k, O →+* A k) :
    vista (fun k => (0 : M.G.pt (b k))) = 0 := by
  simpa [-add_self_eq_zero] using
    (vista_add (fun k => (0 : M.G.pt (b k))) (fun _ => 0)).symm

namespace Pins

variable {P : M.Pins g} {x : ∀ k, M.G.pt (b k)}

lemma vista_at (P : M.Pins g) (b : ∀ k, O →+* A k) (j : Fin P.r) :
    vista (fun k => P.atPt (b k) j) = P.atPt _ j := by
  unfold vista; rw [bundle_at,map_atPt]


omit [∀ k, IsLocalRing (A k)] in
private lemma vista_dot (d : Fin n → O) (a : ∀ k, Fin n → A k) :
    (base horizon b ∘ d) ⬝ᵥ (fun j => skyline (fun k => a k j)) =
      skyline (fun k => (b k ∘ d) ⬝ᵥ a k) := by
  let B := RingHom.pi b
  rw [show base horizon b ∘ d = skyline ∘ B ∘ d from rfl]
  change _ ⬝ᵥ (skyline ∘ (fun j k => a k j)) = _
  rw [← skyline.map_dotProduct]
  congr 1
  funext k
  simp [B,dotProduct]


lemma vista_here (h : ∀ k, P.Here (x k)) : P.Here (vista x) := by
  choose a ha using fun k => M.exists_coords (x k + P.atPt (b k) P.first)
  have c := vista_coords ha
  rw [vista_add,vista_at] at c
  rw [Here,c.frame_iff,vista_dot]
  exact (mk_unit _).mpr (.of_forall fun k => (ha k).frame_iff.mp (h k))


lemma coord_vista (h : ∀ k, P.Here (x k)) (j : Fin g) :
    P.coord (vista x) j = skyline (fun k => P.coord (x k) j) := by
  choose a ha using fun k => M.exists_coords (x k + P.atPt (b k) P.first)
  have c := vista_coords ha
  rw [vista_add,vista_at] at c
  have hv := vista_here h
  apply (c.frame_iff.mp hv).mul_right_cancel
  rw [coord, ratio_mul hv c,vista_dot,vista_dot, ← map_mul]
  exact congrArg skyline (funext fun k => (ratio_mul (h k) (ha k) _).symm)


lemma vista_good [IsNoetherianRing O] (h : ∀ k, P.Good (x k)) :
    P.Good (vista x) := by
  refine ⟨vista_here (fun k => (h k).here),?_⟩
  rw [← vista_at, ← vista_add]
  exact P.project.tangentLocus.contains_map
    (bundle_open _ fun k => (h k).et) skyline rfl

end Pins
end Sketch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
