module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Tilt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageLC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Extend

/-!
# Mirror lemma: elementary gluing of compactly supported primitives
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge

open BSD.Plate BSD.Plate.Sing Set Filter _root_.Topology Topology

namespace Mirror

variable {G : Type} [Group G]
variable {X : Type} [TopologicalSpace X]

abbrev K (X : Type) [TopologicalSpace X] := CoCompact X ℚ

/-- Zero in germs along a set. -/
def Fades (a : K X) (s : Set X) : Prop := ∀ x ∈ s, zeroNear x a.val

variable {a b c : CoCompact X ℚ} {s t : Set X}

lemma Fades.zero : Fades (0 : K X) s := fun _ _ => zeroNear.zero
lemma Fades.mono (h : Fades a s) (he : t ⊆ s) : Fades a t := fun _ hx => h _ (he hx)
lemma Fades.add (h : Fades a s) (k : Fades b s) : Fades (a+b) s :=
  fun x hx => (h x hx).add (k x hx)
lemma Fades.sub (h : Fades a s) (k : Fades b s) : Fades (a-b) s :=
  fun x hx => (h x hx).sub (k x hx)
lemma Fades.d (h : Fades a s) : Fades ((K X).d a) s := fun x hx => (h x hx).d
lemma Fades.part (h : Fades a s) (i) : Fades ((K X).part i a) s := fun x hx => (h x hx).part i
lemma Fades.smul (h : Fades a s) (r : ℚ) : Fades (r • a) s := fun x hx => (h x hx).smul r
lemma Fades.union (hs : Fades a s) (ht : Fades a t) : Fades a (s ∪ t) :=
  fun x hx => hx.elim (hs x) (ht x)

/-- Having a primitive, also with compact supports, locally along a set. -/
def Wins (a : K X) (s : Set X) : Prop := ∃ b, Fades (a-(K X).d b) s

lemma Fades.wins (h : Fades a s) : Wins a s := ⟨0, by simpa⟩
lemma Wins.mono (h : Wins a s) (e : t ⊆ s) : Wins a t := ⟨_, h.choose_spec.mono e⟩

lemma Wins.empty : Wins a ∅ := Fades.wins (fun _ hx => hx.elim)
lemma Wins.zero : Wins (0 : K X) s := Fades.zero.wins

lemma Wins.add (h : Wins a s) (k : Wins b s) : Wins (a+b) s := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,k⟩ := k
  exact ⟨c+d, by rw [map_add,add_sub_add_comm]; exact h.add k⟩

lemma near_cut {x : X} (h : s ∈ 𝓝 x) (v : Co X ℚ) :
    zeroNear x (v - cut s v) := by
  rw [← eq_sub_of_add_eq' (cut_add_compl s v)]
  refine notMem_supp.mp fun hx => ?_
  have he := (supp_cut _ _ hx).1
  rw [closure_compl] at he
  exact he (mem_interior_iff_mem_nhds.mpr h)

/-- Patch compact cochains along two closed sets. -/
lemma patch [NormalSpace X] (hs : IsClosed s) (ht : IsClosed t)
    (he : Fades (b-c) (s ∩ t)) :
    ∃ a : K X, Fades (b-a) s ∧ Fades (c-a) t := by
  let d := b-c
  obtain ⟨u,hu,htu,hcu⟩ := normal_exists_closure_subset ht
    (hs.inter (isClosed_supp d.val)).isOpen_compl
    (fun x hx h => h.2 (he x ⟨h.1,hx⟩))
  let e : K X := ⟨cut u d.val, mem_KSub_compact.mpr
    ((supp_compact d).of_isClosed_subset (isClosed_supp _)
      ((supp_cut ..).trans inter_subset_right))⟩
  refine ⟨b-e, ?_, ?_⟩
  · rw [sub_sub_cancel]
    intro x hx
    exact notMem_supp.mp fun h => (hcu (supp_cut _ _ h).1) ⟨hx, (supp_cut _ _ h).2⟩
  · rw [show c - (b-e) = -(d-e) by dsimp [d]; abel]
    intro x hx
    exact (near_cut (hu.mem_nhds (htu hx)) d.val).neg

/-- Patch primitives when they differ by a boundary near the intersection. -/
lemma paste [NormalSpace X] (hs : IsClosed s) (ht : IsClosed t)
    (hb : Fades (a - (K X).d b) s) (hc : Fades (a - (K X).d c) t)
    (he : Wins (b-c) (s ∩ t)) :
    Wins a (s ∪ t) := by
  obtain ⟨z,hz⟩ := he
  rw [sub_sub] at hz
  obtain ⟨w,p,q⟩ := patch hs ht hz
  refine ⟨w, Fades.union ?_ ?_⟩
  · have h := hb.add p.d
    rwa [map_sub, sub_add_sub_cancel] at h
  · have h := hc.add q.d
    rwa [map_sub,map_add,DG.d_d,add_zero,sub_add_sub_cancel] at h

lemma wins_finite [T4Space X] (hs : s.Finite) (h : ∀ x ∈ s, Wins a {x}) : Wins a s := by
  induction s, hs using Finite.induction_on with
  | empty => exact Wins.empty
  | @insert x s hx hs ih =>
    obtain ⟨b,hb⟩ := h x (.inl rfl)
    obtain ⟨c,hc⟩ := ih (fun y hy => h y (.inr hy))
    rw [← singleton_union]
    refine paste isClosed_singleton hs.isClosed hb hc ?_
    rw [singleton_inter_of_notMem hx]
    exact Wins.empty

/-- At a point with vanishing augmentation, any closed germ is exact. -/
lemma wins_point [T2Space X] [LocallyCompactSpace X] [OpenLC X] {x : X}
    (h : zeroNear x ((Co X ℚ).d a.val)) (hv : atPt x a.val = 0) :
    Wins a {x} := by
  obtain ⟨s,⟨hx,hs,contract⟩,hz⟩ := (OpenLC.basis x).mem_iff.mp h.eventually
  let y : s := ⟨x,hx⟩
  have hd : (Co s ℚ).Cycle (res s ℚ a.val) := by
    unfold DG.Cycle
    rw [DG.Hom.d_apply₀]
    exact (res_eq_zero hs).mpr (fun _ hy => hz hy)
  obtain ⟨b,hb⟩ := (DG.cl_eq_zero hd).mp
    ((bAtPt_bijective _ ℚ y).injective
      (by rw [bAtPt_cl,map_zero]; exact (atPt_pull ..).trans hv))
  obtain ⟨c,rfl⟩ := res_surjective _ _ b
  have hn : zeroNear x (a.val - (Co X ℚ).d c) :=
    zeroNear_iff.mpr ⟨s,hs.mem_nhds hx, by rw [map_sub,← DG.Hom.d_apply₀,hb,sub_self]⟩
  obtain ⟨t,ht,htx⟩ := exists_compact_mem_nhds x
  let k : K X := ⟨cut t c, mem_KSub_compact.mpr
    (ht.closure.of_isClosed_subset (isClosed_supp _)
      ((supp_cut ..).trans inter_subset_left))⟩
  refine ⟨k, ?_⟩
  rintro _ rfl
  have he := hn.add (near_cut htx c).d
  rw [map_sub,sub_add_sub_cancel] at he
  exact he

/-- A continuous left action. -/
structure Action (G X : Type) [Group G] [TopologicalSpace X] where
  go : G → X → X
  continuous : ∀ g, Continuous (go g)
  one : ∀ x, go 1 x = x
  mul : ∀ g h x, go (g*h) x = go g (go h x)

namespace Action

variable (A : Action G X)

def homeo (g : G) : X ≃ₜ X where
  toFun := A.go g
  invFun := A.go g⁻¹
  left_inv x := by rw [← A.mul,inv_mul_cancel,A.one]
  right_inv x := by rw [← A.mul,mul_inv_cancel,A.one]
  continuous_toFun := A.continuous _
  continuous_invFun := A.continuous _

lemma openEmb (g : G) : IsOpenEmbedding (A.go g) := (A.homeo g).isOpenEmbedding

lemma proper (g : G) : Tendsto (A.go g) (cocompact X) (cocompact X) :=
  (A.homeo g).map_cocompact.le

/-- A closed invariant set. -/
structure Sector (s : Set X) : Prop where
  closed : IsClosed s
  go : ∀ g, MapsTo (A.go g) s s

variable {A}

lemma Sector.union (hs : A.Sector s) (ht : A.Sector t) : A.Sector (s ∪ t) :=
  ⟨hs.closed.union ht.closed, fun g _ hx => Or.imp (fun h => hs.go g h) (fun h => ht.go g h) hx⟩

lemma Sector.inter (hs : A.Sector s) (ht : A.Sector t) : A.Sector (s ∩ t) :=
  ⟨hs.closed.inter ht.closed, fun g _ hx => ⟨hs.go g hx.1, ht.go g hx.2⟩⟩

variable (A)

def core (s : Set X) := ⋂ g, A.go g ⁻¹' s

lemma core_subset : A.core s ⊆ s := fun x hx => by
  rw [← A.one x]
  exact mem_iInter.mp hx 1

lemma sector_core (hs : IsClosed s) : A.Sector (A.core s) :=
  ⟨isClosed_iInter fun g => hs.preimage (A.continuous g), fun g x hx =>
    mem_iInter.mpr fun h => by
      rw [mem_preimage, ← A.mul]
      exact mem_iInter.mp hx (h*g)⟩

variable [Fintype G] [T4Space X]

lemma wins_nhds (x : X) (h : ∀ g, Wins a {A.go g x}) :
    ∃ s ∈ 𝓝 x, A.Sector s ∧ Wins a s := by
  obtain ⟨b,hb⟩ := wins_finite (finite_range (fun g => A.go g x)) (forall_mem_range.mpr h)
  obtain ⟨u,hu,he,hcl⟩ := normal_exists_closure_subset (finite_range _).isClosed
    (isOpen_zeroNear _) (fun y hy => hb y hy)
  refine ⟨_, ?_, A.sector_core (isClosed_closure (s := u)),
    ⟨b,fun _ hy => hcl (A.core_subset hy)⟩⟩
  exact iInter_mem.mpr fun g => (A.continuous g).continuousAt
    (mem_of_superset (hu.mem_nhds (he (mem_range_self g))) subset_closure)

variable [LocallyCompactSpace X]

omit [T4Space X] in
lemma wins_cocompact (a : K X) : ∃ s ∈ cocompact X, A.Sector s ∧ Wins a s := by
  obtain ⟨t,hn,hk⟩ := (supp_compact a).nhdsSet_basis_isCompact.ex_mem
  have hs := A.sector_core (isOpen_interior (s := t)).isClosed_compl
  exact ⟨_, iInter_mem.mpr (fun g => A.proper g (mem_of_superset hk.compl_mem_cocompact
    (compl_subset_compl.mpr interior_subset))), hs,
    Fades.wins fun _ hx => notMem_supp.mp fun h =>
      A.core_subset hx (mem_interior_iff_mem_nhds.mpr (nhds_le_nhdsSet h hn))⟩

/-- Closed invariant cover reduction. -/
lemma wins_cover {F : Set X} (hF : A.Sector F)
    (point : ∀ x ∈ F, Wins a {x})
    (glue : ∀ s t, A.Sector s → A.Sector t → s ⊆ F → t ⊆ F →
      Wins a s → Wins a t → Wins a (s ∪ t)) :
    Wins a F := by
  let p (v : Set X) := ∃ s, A.Sector s ∧ s ⊆ F ∧ Wins a s ∧ v ⊆ s
  obtain ⟨w,hw,hws,hww⟩ := A.wins_cocompact a
  obtain ⟨v,hv,hvw⟩ := mem_cocompact.mp hw
  have h : p (v ∩ F) := by
    refine (hv.inter_right hF.closed).induction_on ?_ ?_ ?_ ?_
    · exact ⟨_, hws.inter hF, inter_subset_right, hww.mono inter_subset_left, empty_subset _⟩
    · rintro s t he ⟨u,h,k,l,m⟩
      exact ⟨u,h,k,l,he.trans m⟩
    · rintro _ _ ⟨s,h,i,j,k⟩ ⟨t,r,l,m,n⟩
      exact ⟨_, h.union r, union_subset i l, glue _ _ h r i l j m, union_subset_union k n⟩
    · intro x hx
      obtain ⟨s,hs,ht,hw⟩ := A.wins_nhds x (fun g => point _ (hF.go g hx.2))
      exact ⟨s ∩ F, inter_mem (mem_nhdsWithin_of_mem_nhds hs)
        (mem_of_superset self_mem_nhdsWithin inter_subset_right),
        _, ht.inter hF, inter_subset_right, hw.mono inter_subset_left, subset_rfl⟩
  obtain ⟨s,hs,he,k,hv⟩ := h
  refine (glue _ _ hs (hws.inter hF) he inter_subset_right k
    (hww.mono inter_subset_left)).mono ?_
  intro x hx
  by_cases hm : x ∈ v
  · exact .inl (hv ⟨hm,hx⟩)
  · exact .inr ⟨hvw hm, hx⟩

end Action

namespace Action

variable [Fintype G] (A : Action G X) (χ : G →* ℤˣ)

abbrev kp (g : G) := kPull (A.continuous g) (A.proper g) ℚ

/-- Signed projection on compact cochains. -/
def shade : (K X).Hom (K X) := tilt χ A.kp

lemma shade_eq (a) : A.shade χ a = tilt χ (fun g => A.kp g a) :=
  map_tilt' χ (fun f : (K X).Hom (K X) => f a) (fun _ _ => rfl) _

lemma shade_H (a) : (A.shade χ).H a = tilt χ (fun g => (A.kp g).H a) :=
  map_tilt' χ (fun f : (K X).Hom (K X) => f.H a)
    (fun _ _ => by rw [DG.Hom.H_add]; rfl) _

omit [Fintype G] in
lemma kp_kp (g h) (a) : A.kp g (A.kp h a) = A.kp (h*g) a := by
  rw [kp,kp,kPull_kPull,kp]
  exact DFunLike.congr_fun (kPull_congr _ _ _ _ _ (A.mul h g)).symm a

lemma shade_idem (a) : A.shade χ (A.shade χ a) = A.shade χ a := by
  simp only [shade_eq]
  exact tilt_idem χ (fun g => A.kp g) (fun g => map_add _) A.kp_kp _

/-- Every point has a negative fixer. -/
def Mirrored (s : Set X) := ∀ x ∈ s, ∃ g, χ g = -1 ∧ A.go g x = x

variable {A} {χ}

lemma atPt_zero (ha : A.shade χ a = a) {x : X}
    (hx : ∃ g, χ g = -1 ∧ A.go g x = x) : atPt x a.val = 0 := by
  rw [shade_eq] at ha
  obtain ⟨g,hg,hx⟩ := hx
  have h := (tilt_fixed_iff χ (fun g => A.kp g) (fun g => map_add _) A.kp_kp a).mp ha g
  rw [hg,Units.smul_def] at h
  norm_num at h
  have hp : pull (A.continuous g) ℚ a.val = -a.val := congrArg Subtype.val h
  have e := congrArg (atPt x) hp
  rw [atPt_pull,hx,map_neg] at e
  linarith

lemma fades_shade (χ : G →* ℤˣ) (hs : A.Sector s) (ha : Fades a s) :
    Fades (A.shade χ a) s := by
  rw [shade_eq]
  apply tilt_induction χ (fun a => Fades a s) (fun _ _ => Fades.add) (fun _ _ h => h.smul _)
  exact fun g _ hx => (ha _ (hs.go g hx)).pull (A.continuous g)

lemma wins_shaded {i} (hs : A.Sector s) (ha : A.shade χ a = a)
    (hai : (K X).Deg i a) (h : Wins a s) :
    ∃ b, Fades (a - (K X).d b) s ∧ A.shade χ b = b ∧ (K X).Deg (i-1) b := by
  obtain ⟨b,h⟩ := h
  have h := fades_shade χ hs (h.part i)
  rw [map_sub,DG.part_d,hai,map_sub,ha, ← DG.Hom.d_apply₀] at h
  exact ⟨_, h, shade_idem .., (A.shade χ).deg₀ ((K X).deg_part ..)⟩

variable [T4Space X] [LocallyCompactSpace X] [OpenLC X]

theorem wins_deg (n : ℕ) {i : ℤ} (hi : i < n)
    (hs : A.Sector s) (hm : A.Mirrored χ s)
    (ha : A.shade χ a = a) (hd : Fades ((K X).d a) s)
    (hai : (K X).Deg i a) : Wins a s := by
  induction n generalizing i a s with
  | zero =>
    have ha0 := KCo_GE _ _ (by simpa using hi) hai
    subst a
    exact Wins.zero
  | succ n ih =>
    apply A.wins_cover hs
    · exact fun x hx => wins_point (hd x hx) (atPt_zero ha (hm x hx))
    · intro u v hu hv hu' _ bu bv
      obtain ⟨b,b1,b2,b3⟩ := wins_shaded hu ha hai bu
      obtain ⟨c,c1,c2,c3⟩ := wins_shaded hv ha hai bv
      refine paste hu.closed hv.closed b1 c1
        (ih ?_ (hu.inter hv) (fun x hx => hm x (hu' hx.1)) (by rw [map_sub,b2,c2]) ?_ (b3.sub c3))
      · omega
      · rw [map_sub, ← sub_sub_sub_cancel_left _ _ a]
        exact (c1.mono inter_subset_right).sub (b1.mono inter_subset_left)

/-- Compact signed cochain, closed along a mirrored sector:
exact there, with compact supports. -/
theorem wins (hs : A.Sector s) (hm : A.Mirrored χ s)
    (ha : A.shade χ a = a) (hd : Fades ((K X).d a) s) :
    Wins a s := by
  refine DG.of_parts (fun b => Wins b s) Wins.zero (fun _ _ => Wins.add) fun i => ?_
  refine wins_deg (i.toNat+1) ?_ hs hm ?_ ?_ ((K X).deg_part ..)
  · omega
  · rw [← DG.Hom.part_apply₀, ha]
  · simpa [DG.part_d] using hd.part (i+1)

end Action
end Mirror
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge
