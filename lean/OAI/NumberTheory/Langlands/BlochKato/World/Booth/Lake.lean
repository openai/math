module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Signal
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Bunting
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.PoolStable
public import OAI.NumberTheory.Langlands.BlochKato.Section.StableClosure

/-!
# Stability of pond
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Booth

open Section ArithmeticIntersections Packet Mark

open Square Viewer MarkerBridge

attribute [local instance] World.good

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}
  [LMS.CompletionTheory.{0}]
  {b : W.Booth T} {i : Bool} {p : T.Bad} {h : Heat W.Ext}
  {R : b.Room i p → W.Sea p.val → Prop}

theorem air_supported (x : W.Air p.val) : Supported x := by
  obtain ⟨s,l,k⟩ := x.ref.supported
  exact ⟨s,l,Yard.supports_ref.mp k⟩

theorem air_tiles : Tiles (Set.univ : Set (W.Air p.val)) Yard.tensor where
  left _ := Yard.ext (by simp)
  right _ := Yard.ext (by simp)
  dist_sq := by
    intro s t hs ht d x x' y y' _ _ _ _ i i' j j'
    rw [Yard.dist_eq, Yard.dist_eq x, Yard.dist_eq y, Yard.ref_tensor, Yard.ref_tensor,
        mul_pow, mul_pow, mul_pow,
        Mega.Ref.centered_dist_tensor_sq x.centered x'.centered, mul_add]
    exact ⟨s,t,hs,ht,
      (Yard.supports_ref.mpr i).prod (Yard.supports_ref.mpr i'),
      (Yard.supports_ref.mpr j).prod (Yard.supports_ref.mpr j'), d⟩

namespace Fleets

variable (c : Fleets b i p h R)
include c

theorem pond_portable : Portable (b.Pond i p R) :=
  ⟨Yard.dist_smul, Yard.smul_zero, c.pond_sym, fun _ => air_supported _⟩

theorem horn_portable : Portable (b.horn i p) where
  dist_sym := Scope.liftAction_dist _ Sym
  zero_sym := Scope.liftAction_zero _ Sym
  mem_sym := c.horn_sym
  localizes hx := by
    obtain ⟨z,k⟩ := c.paired hx
    obtain ⟨s,l,u⟩ := air_supported z
    exact ⟨s,l,(c.supports_iff ⟨hx,k⟩).mpr u⟩

variable [Cart.WindowAPI] [Fam.BasicAPI] [Scope.SunAPI]

theorem pond_span : RaySpan (b.Pond i p R) where
  closed := c.pond_closed
  convex := c.pond_convex
  zero := c.pond_zero
  spans S cl co incl := by
    rintro z ⟨x,hx,k⟩
    refine c.induction (fun _ w => w ∈ S) (cl.preimage continuous_snd)
      (fun _ _ _ _ a b _ h h' => co a b h h') ?_ hx k
    intro a ha t ht
    obtain ⟨u,q⟩ := c.exists_label ha
    refine ⟨u,q,incl ⟨⟨_,note_mem ha ht,q t ht⟩,?_⟩⟩
    intro s hs hs'
    obtain ⟨t',e⟩ := Scope.Pool.Valid.sun_extend c.window.valid (spark a) t hs hs'
    have h' := horn_sun (p := p) (show spark a ∈ b.viewer.wick i from ⟨a,ha,rfl⟩) t'
    obtain ⟨w,j⟩ := c.paired h'
    exact ⟨w,⟨_,h',j⟩,(c.sim.eq_iff (c.interp_pair c.zero j hs.le hs') (q t ht)).mpr e⟩

theorem pond_stable : Stable (b.Pond i p R) Yard.tensor :=
  air_tiles.stable c.pond_portable c.pond_span (Set.subset_univ _)

theorem pond_project {x y : W.Air p.val} (hx : x ∈ b.Pond i p R) (d : Apart x y) :
    geoProj (b.Pond i p R) (x.tensor y) = x.tensor (geoProj (b.Pond i p R) y) :=
  air_tiles.proj_right c.pond_portable c.pond_span (Set.subset_univ _) hx trivial d

end Fleets

section
variable (b i p R)

def outbound (x : b.Room i p) : W.Air p.val :=
  Classical.epsilon fun z => R x z.ref

def inbound (z : W.Air p.val) : b.Room i p :=
  Classical.epsilon fun x => Moored R x z

def pondPool : (b.F.farScope i p).Pool where
  gen := b.viewer.wick i
  set := b.horn i p
  tensor x y :=
    b.inbound i p R ((b.outbound i p R x).tensor (b.outbound i p R y))

end

namespace Fleets

variable (c : Fleets b i p h R)
include c

theorem outbound_eq {x} {z : W.Air p.val} (k : R x z.ref) :
    b.outbound i p R x = z := by
  have h : R x (b.outbound i p R x).ref :=
    Classical.epsilon_spec (p := fun z : W.Air p.val => R x z.ref) ⟨z,k⟩
  exact (c.sim.eq_iff h k).mpr rfl

omit c in
theorem inbound_moored {z} (hz : z ∈ b.Pond i p R) :
    Moored R (b.inbound i p R z) z :=
  Classical.epsilon_spec (p := fun x => Moored R x z) hz

theorem inbound_eq {x z} (k : Moored R x z) :
    b.inbound i p R z = x :=
  (c.sim.eq_iff (inbound_moored ⟨_,k⟩).2 k.2).mp rfl

theorem poolTensor {x y} {z w : W.Air p.val} (a : R x z.ref) (f : R y w.ref) :
    (b.pondPool i p R).tensor x y = b.inbound i p R (z.tensor w) := by
  simp only [pondPool,c.outbound_eq a,c.outbound_eq f]

variable [Cart.WindowAPI] [Fam.BasicAPI] [Scope.SunAPI]

theorem poolPair {x y z w} (a : Moored R x z) (f : Moored R y w)
    (d : Apart x y) :
    Moored R ((b.pondPool i p R).tensor x y) (z.tensor w) := by
  rw [c.poolTensor a.2 f.2]
  refine inbound_moored (c.pond_stable.mem ⟨_,a⟩ ⟨_,f⟩ ?_)
  obtain ⟨s,t,hs,ht,i,j,d⟩ := d
  exact ⟨s,t,hs,ht,(c.supports_iff a).mp i,(c.supports_iff f).mp j,d⟩

theorem poolLaw : (b.pondPool i p R).TensorLaw where
  tensor_zero hx := by
    obtain ⟨_,a⟩ := c.paired hx
    rw [c.poolTensor a c.zero, air_tiles.right trivial]
    exact c.inbound_eq ⟨hx,a⟩
  zero_tensor hy := by
    obtain ⟨_,a⟩ := c.paired hy
    rw [c.poolTensor c.zero a, air_tiles.left trivial]
    exact c.inbound_eq ⟨hy,a⟩
  tensor_mem hs ht d _ _ hx hy i j := by
    obtain ⟨_,a⟩ := c.paired hx
    obtain ⟨_,f⟩ := c.paired hy
    exact (c.poolPair ⟨hx,a⟩ ⟨hy,f⟩ ⟨_,_,hs,ht,i,j,d⟩).1
  tensor_dist hs ht d _ _ _ _ hx hx' hy hy' i i' j j' := by
    obtain ⟨_,a⟩ := c.paired hx
    obtain ⟨_,a'⟩ := c.paired hx'
    obtain ⟨_,f⟩ := c.paired hy
    obtain ⟨_,f'⟩ := c.paired hy'
    have k := (c.poolPair ⟨hx,a⟩ ⟨hy,f⟩ ⟨_,_,hs,ht,i,j,d⟩).2
    have k' := (c.poolPair ⟨hx',a'⟩ ⟨hy',f'⟩ ⟨_,_,hs,ht,i',j',d⟩).2
    rw [← c.paired_dist k k', ← c.paired_dist a a', ← c.paired_dist f f']
    exact air_tiles.dist_sq hs ht d trivial trivial trivial trivial
      ((c.supports_iff ⟨hx,a⟩).mp i) ((c.supports_iff ⟨hx',a'⟩).mp i')
      ((c.supports_iff ⟨hy,f⟩).mp j) ((c.supports_iff ⟨hy',f'⟩).mp j')

theorem pondPool_valid : (b.pondPool i p R).Valid where
  toTensorLaw := c.poolLaw
  mean_zero := c.mean_wick
  sun_mem := horn_sun
  zero_mem := c.horn_zero
  closed := horn_closed
  convex := horn_convex
  hull _ g cl co :=
    horn_span cl co fun a ha t _ => g _ ⟨a,ha,rfl⟩ t
  symm := c.horn_sym
  gate := c.horn_circuit

theorem small_valid : (b.small i p).Valid :=
  c.pondPool_valid.build

theorem small_eq : (b.small i p).set = b.horn i p :=
  c.pondPool_valid.build_set

theorem water_eq : b.water i p R = b.Pond i p R := by
  unfold water
  rw [c.small_eq]
  rfl

theorem tensor_eq {x y} (hx : x ∈ b.horn i p) (hy : y ∈ b.horn i p)
    (d : Apart x y) :
    (b.small i p).tensor x y = (b.pondPool i p R).tensor x y := by
  have t := c.small_valid.toTensorLaw.tiles
  rw [c.small_eq] at t
  have k := t.stable c.horn_portable (c.pondPool_valid.raySpan c.window.valid)
    (Set.Subset.refl _)
  exact k.unique c.poolLaw.tiles hx hy d

end Fleets

end OAI.NumberTheory.Langlands.BlochKato.World.Booth
