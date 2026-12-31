module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon.Cable
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream.Anchor

/-!
# Changing cables at a postcard
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
open Scale Studio Twist _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Stream

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G] [Stabilizers G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [HasContact G]
variable {I : Batch}

variable {p : Panel G}
open HB

structure Hop (p : Panel G) (e : Seam G) (c c' : Cable I G) : Prop where
  post : Postcard e
  left : c.OK p
  right : c'.OK p
  pop : HTriad (turn (HS.const I e)) c.b c'.b
  dose : HTriad (turn (HS.const I e)) c.g c'.g

variable {e : Seam G} {c c' : Cable I G}

theorem Cable.Rich.hop [PaletteAPI G] (r : c.Rich p) (post : Postcard e) :
    ∃ c' : Cable I G, Hop p e c c' ∧ c'.fare = natScale ^ 5 := by
  obtain ⟨b,t,broad,pop⟩ := PaletteAPI.sample_triangle post.turn r.sample
  obtain ⟨g,noise,dose⟩ := PaletteAPI.noise_triangle post.turn r.noise
  rw [← HS.turn_const] at pop dose
  exact ⟨⟨b,g,_⟩, ⟨post,r.ok,⟨⟨t,broad⟩,noise,Or.inr rfl⟩,pop,dose⟩,rfl⟩

abbrev truck (S : Finset (Place ℚ)) (x' x : ℕ) (e : Seam G) : Trip I G x' x :=
  ⟨HS.const I e, tab S x'⟩

/-- y,z reserved and distinct from x. -/
structure Room (x y z : ℕ) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

variable [PaletteAPI G] (S : Finset (Place ℚ)) {x x' y z : ℕ}

theorem mail_ok (p : Panel G) (post : Postcard e) (ne : x' ≠ x) :
    (mail S x' x e).Ok (I := I) (Envoy S) :=
  (post.trial I p.P).familiar.envoy ne
    (pow_le_pow_right₀ natScale_ge_one (by decide))

theorem Hop.budget (h : Hop p e c c') (ne : x' ≠ x)
    (l : Room x y z) (r : Room x' y z) :
    Fuse.Budgets (Envoy S) (c.fuse S x y z) (c'.fuse S x' y z)
      (truck S x' x e) := by
  have b := (h.left.thickB S l.xy z).ok
  have rate : (natScale : HB I) ^ 3 ≤ natScale ^ 5 :=
    pow_le_pow_right₀ natScale_ge_one (by decide)
  have line := (h.post.trial I p.P).familiar
  have ok : (truck S x' x e).Ok (I := I) (Envoy S) := line.envoy ne rate
  refine ⟨b,(h.left.thickG S l.xz y).ok,h.right.thickB S r.xy z,
    h.right.thickG S r.xz y,ok,ok.turn,?_,?_,?_,?_,?_⟩
  · change Envoy S x' x _ (tab S x' + tab S x' : HD I G)
    unfold tab
    rw [← pike_add]
    exact line.envoy ne (le_add_of_le_of_nonneg rate (pow_nonneg natScale_nonneg _))
  · refine (pike_mono S x' h.right.cheapB).trans ?_
    exact le_add_of_nonneg_left b.fee_nonneg
  · exact le_add_of_nonneg_left ok.fee_nonneg
  · change ({z,x} : Set ℕ) ≠ {x,x'}
    intro eq
    have : z ∈ ({x,x'} : Set ℕ) := eq ▸ Set.mem_insert _ _
    simp [l.xz.symm, r.xz.symm] at this
  · change ({x',y} : Set ℕ) ≠ {x,x'}
    intro eq
    have : y ∈ ({x,x'} : Set ℕ) := by rw [← eq]; simp
    simp [l.xy.symm, r.xy.symm] at this

open scoped Studio.Slices Studio.RowGrowth

theorem mail_relay {R : Type} [Ring R] {F : Fabric R (HD I G)}
    {K : Set (HD I G)} (eq : K = edge x' x e)
    (use : p.Use F) (post : Postcard e) (ne : x' ≠ x) :
    F.Monic K (haul S x) ∧
      ∃ f : F.Op F K (fare S x' - haul S x), f.Relay (fare S x') := by
  subst K
  have trial := post.trial I p.P
  have nn : 0 ≤ (natScale : HB I)^14 := pow_nonneg natScale_nonneg _
  have mon : F.Monic (edge x' x e) (haul S x) :=
    use.monic (SafeCuts.seam_mark ne trial.nonneg (HP.stamp_nonneg S nn) trial.short).symm
  obtain ⟨_,_,_,t,c,h⟩ := trial.familiar
  suffices g : F.Guard (insert (haul S x) (edge x' x e)) (fare S x') from
    ⟨mon,_,mon.relay_ok g⟩
  rw [edge, Set.pair_comm]
  refine t.dab.spray S ne nn ?_ use
  refine (((t.dab.share_left c h).mono_right
    (one_le_pow₀ natScale_ge_one)).add_left (c.mul_right_one nn)).trans_pico ?_
  apply pico_via_mul
  intro n
  row_growth []

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
