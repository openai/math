module

public import OAI.NumberTheory.EllipticRank.ANG.Paint.Pmix

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {P : Setup K S}
variable {α β A : Type} {p : Nat.Primes}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}

open Set Filter
open scoped Topology Pointwise RealInnerProductSpace

variable {U : Set (Space ι)}

/-- Strict translate of the cone still impossible. -/
private lemma buffer (c : HBd U)
    (g : ∀ q ∈ closure U, mom ι q ∉ k.cone) :
    ∃ p ∈ interior k.cone, ∀ q ∈ U, mom ι q + p ∉ k.cone := by
  obtain ⟨m,b,h⟩ := c
  let C := {p ∈ k.cone | p none ≤ b+1}
  let D := (mom ι).symm ⁻¹' closure U
  have hc : IsClosed (C - D) := by
    rw [sub_eq_add_neg]
    exact (isClosed_closure.preimage (mom ι).symm.continuous).neg.add_left_of_isCompact
      (k.cone_slice_compact _)
  have ne : 0 ∉ C - D := by
    rintro ⟨p,hp,q,hq,e⟩
    obtain rfl := sub_eq_zero.mp e
    apply g _ hq
    simpa using hp.1
  obtain ⟨s,hs⟩ := k.solid
  have lim : Tendsto (fun t : ℝ => t • dir s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.smul (tendsto_const_nhds (x := dir s))) :
      Tendsto (fun t : ℝ => t • dir s) (𝓝[>] 0) (𝓝 ((0 : ℝ) • dir s)))
  obtain ⟨t,ht,p⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
    (lim.eventually (hc.isOpen_compl.mem_nhds ne))).exists
  refine ⟨_, Sector.smul_interior ht.1 ((Sector.dir_mem_interior_cone _).mpr hs),
    fun q hq hmem => p ⟨_,⟨hmem,?_⟩,mom ι q,?_, add_sub_cancel_left _ _⟩⟩
  · simpa using add_le_add (h hq).2.le ht.2
  · change _ ∈ _ ⁻¹' _
    rw [mem_preimage,ContinuousLinearEquiv.symm_apply_apply]
    exact subset_closure hq

lemma bare_cut (w : World S p α) (F : Frame S) {U : Set F.M} {l : F.M} {b : ℝ}
    (c : IsCut U l b) {x : α → ℤ}
    (L : Bare w F (U ∩ half l b) x) (R : Bare w F (U ∩ half (-l) (-b)) x) :
    Bare w F U x := by
  unfold Bare iproj at *
  rw [← proj_cut w F c,L,R,add_zero]

variable {d : Desk P α} {x : α → ℤ}

/-- Weak haze follows from the face walls, for any exact presentation of the cone. -/
lemma haze_walls (N : Finset (Face ι)) (nz : 0 ∉ N)
    (exactly : ∀ p, p ∈ k.cone ↔ ∀ f ∈ N, f p ≤ 0)
    (wall : ∀ f ∈ N, d.Wall (frame a) (dual ι f) x) :
    Haze a k d x := by
  intro v U cell c g
  obtain ⟨p,hp,z⟩ := buffer c g
  have neg : ∀ f ∈ N, f p < 0 := by
    intro f mf
    have s : k.cone ⊆ f ⁻¹' Iic 0 := fun q mq => (exactly q).mp mq _ mf
    have t := interior_mono s hp
    rw [Wind.interior_half (by rintro rfl; contradiction)] at t
    exact t
  obtain ⟨b,hb,r⟩ : ∃ b > (0:ℝ), ∀ f ∈ N, b < -f p := by
    apply (eventually_mem_nhdsWithin.and _ : ∀ᶠ b in 𝓝[>] (0:ℝ), _).exists
    rw [eventually_all_finset]
    exact fun f mf => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (neg_pos.mpr (neg f mf)))
  refine or_inside cell N b nz (fun _ => hb.ne') (fun V => Bare (d.world v) (frame a) V x)
    (fun _ _ _ _ cut => bare_cut _ _ cut) ?_ ?_
  · intro V s cv f mf m
    have lo : ∀ q ∈ V, b ≤ ⟪dual ι f, q⟫ := by
      intro q hq; rw [dual_inner]; exact (m q hq).le
    exact wall f mf v V cv (c.mono s) ⟨b,hb,lo⟩ Int.cast
  · intro V s cv m
    have e : V = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
      z q (s hq) ((exactly _).mpr fun f mf => by
        rw [map_add]; linarith only [m q hq f mf,r f mf])
    subst V
    exact (d.world v).M.wact.empty (frame a) _

/-- Sharper confinement available on fresh pads. -/
def Crisp (a : Chart S ι) (k : Sector ι) (d : Desk P α) (x : α → ℤ) : Prop :=
  Haze a k d x ∧
    ∀ v, ∀ U : Set (Space ι), IsCell U → PosBand U →
      (∀ q ∈ U, mom ι q ∉ interior k.cone) →
        Bare (d.world v) (frame a) U x

lemma Crisp.carry {d' : Desk P β} {x' : β → ℤ}
    (h : Crisp a k d x) (j : d.Carries x d' x') : Crisp a k d' x' :=
  ⟨h.1.carry j, fun v U c b g => (j v).zero (frame a) U c b.hBd Int.cast (h.2 v U c b g)⟩

lemma Crisp.zero : Crisp a k d 0 :=
  ⟨Haze.zero,fun _ _ _ _ _ => bare_zero⟩

open DeskTheory.Proof

lemma crisp_fresh [WAPI] [Finite α] [Nonempty α] {C : Config.Costs S K} {L : Kit C}
    (est : Estate L) (a : Chart S ι) (k : Sector ι) (x : α → ℤ) :
    Crisp a k (L.box (sectorStation C a k α)) x := by
  constructor
  · have n (f : Face ι) (m : f ∈ k.faces) : dual ι f ∈ k.normals :=
      Finset.mem_image_of_mem _ m
    exact haze_walls k.faces k.zero_notMem_faces (fun _ => Sector.cone_faces)
      (fun _ m => (sectorWall a k α est _ (n _ m)).comp x)
  · intro v U c b g
    let w := (L.box (sectorStation C a k α)).world v
    refine or_cone c k b.zero_notMem (fun V => Bare w (frame a) V x)
      (fun _ _ _ _ cut => bare_cut _ _ cut) ?_ ?_
    · intro V s cv f mf m
      have n : dual ι f ∈ k.normals := Finset.mem_image_of_mem _ mf
      have pos : ∀ q ∈ V, 0 ≤ ⟪dual ι f,q⟫ := by
        intro q hq; rw [dual_inner]; exact (m q hq).le
      exact (sectorChamber a k α est).wall _ n v V cv (b.mono s) pos (fun u => x u)
    · intro V s cv m
      have e : V = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq => g q (s hq) (m q hq)
      subst V
      exact w.M.wact.empty (frame a) _

variable {X Y : α → A → ℤ} {z : Sector ι} {T : SKU K A} {r : ℝ}

/-- Discarding outside shards preserves interior ink. -/
lemma Inky.discard [Finite A] (h : Inky a z T r d X)
    (j : ∀ i, Crisp a k d (fun u => Y u i))
    (out : ∀ q ∈ z.cone, q ∉ interior k.cone) :
    Inky a z T r d (X - Y) := by
  intro v c m b ij U cell band g
  rw [show c.form ∘ (X-Y) = c.form ∘ X - c.form ∘ Y from funext fun _ => map_sub _ _ _]
  apply (h v c m b ij U cell band g).sub
  have byCoord (i : A) :=
    (j i).2 v U cell (slab_positive (frame a) band) (fun q m => out _ (g q m))
  unfold World.Tag
  rw [bare_form_oe byCoord]
  exact Ideal.zero_mem _

lemma Inky.wash [Finite A] (h : Inky a z T r d (X+Y))
    (j : ∀ i, Crisp a z d (fun u => X u i)) :
    Wash a z T r d X Y := by
  refine ⟨fun i => (j i).1, fun v c m b ij U cell band =>
    ⟨h v c m b ij U cell band, fun g => ?_⟩⟩
  have byCoord (i : A) :=
    (j i).2 v U cell (slab_positive (frame a) band)
      (fun q m n => g q m (interior_subset n))
  unfold World.Tag
  rw [bare_form_oe byCoord]
  exact Ideal.zero_mem _

end OAI.NumberTheory.EllipticRank.ANG
