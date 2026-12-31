module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Wardrobe
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Kit
public import OAI.NumberTheory.Langlands.Saddle
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Readout
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX.Large

/-! # Amplified local cochains as packets -/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

open GroupTheory.Langlands

open Function

abbrev roomy (S : Finset VPlace) : Large (AbsGal ℚ) (GS.locs S) where
  p := GS.pi S
  cont := map_continuous _
  surj := GS.surjective S
  s v g := (v.val.loc.galMap g * ·)
  act _ _ _ := map_mul _ _ _
  into v := ⟨v.val.loc.galMap, map_continuous _, map_mul _⟩
  back v := ⟨⟨fun t ↦ (v.val.saddle t⁻¹)⁻¹, (v.val.continuous_saddle.comp continuous_inv).inv,
    fun g t ↦ by
      change (v.val.saddle (_ * _)⁻¹)⁻¹ = g * _
      rw [mul_inv_rev, ← map_inv, Place.saddle_mul, mul_inv_rev, inv_inv]⟩⟩
  through _ _ := rfl

namespace Kit

open GC (GMod Row Cx)

variable {R : Type} [Ring R] {W : Nominal R}
    {S : Finset VPlace} (K : Kit W)
    (A B : GMod (GS S)) [Finite A] [DiscreteTopology A] [Finite B] [DiscreteTopology B]

abbrev fiberModule (v : ↥S) := A.res (GS.loc S v)
abbrev fiber (v : ↥S) := (fiberModule A v).homog ((roomy S).s v)

def packOne (v : ↥S) (i : ℕ) :
    K.F.obj ((fiber A v).X i) →ₗ[R] packet W (coat A).dye v i where
  toFun x := ⟨fun t ↦ K.see (coat A).M (K.F.out (fiberModule A v) ((roomy S).s v) i x t),
    (K.F.out_lc (fiberModule A v) ((roomy S).s v) x).comp (K.see (coat A).M), fun g t ↦ by
      change K.see (coat A).M (K.F.out (fiberModule A v) ((roomy S).s v) i x
        (Row.map ((roomy S).s v g) t)) = _
      rw [K.F.out_act]
      exact K.nat (M := (coat A).M) (N := (coat A).M) ((coat A).dye (v.val.loc.galMap g)) _⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ by simp)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ by simp)

lemma packOne_bijective (v : ↥S) (i : ℕ) : Bijective (K.packOne A v i) := by
  constructor
  · intro x y e
    apply K.F.out_inj (fiberModule A v) ((roomy S).s v)
    funext t
    apply (K.see (coat A).M).injective
    exact congrFun (congrArg Subtype.val e) t
  · intro y
    let z t := (K.see (coat A).M).symm (y.val t)
    obtain ⟨x,hx⟩ := K.F.out_lift (fiberModule A v) ((roomy S).s v) z
      ((packet.lc y).comp (K.see (coat A).M).symm) (fun g t ↦ by
        exact (congrArg (K.see (coat A).M).symm (packet.equiv y g t)).trans
          (K.nat_symm (M := (coat A).M) (N := (coat A).M) _ _))
    exact ⟨x,Subtype.ext (funext fun t ↦
      (congrArg (K.see (coat A).M) (congrFun hx t)).trans
        ((K.see (coat A).M).apply_symm_apply _))⟩

lemma packOne_d (v : ↥S) (i : ℕ) (x) :
    K.packOne A v (i+1) (K.F.map ((fiber A v).d i) x) = packet.d (K.packOne A v i x) := by
  apply Subtype.ext
  funext t
  exact (congrArg (K.see (coat A).M)
    (congrFun (K.F.out_d (fiberModule A v) ((roomy S).s v) x) t)).trans
      (Row.cob_val (K.see (coat A).M).toLinearMap.toAddMonoidHom
        (K.F.out (fiberModule A v) ((roomy S).s v) i x) t).symm

abbrev wings := (roomy S).locCx A
abbrev proj (v : ↥S) : Cx.Hom (wings A) (fiber A v) := Cx.proj _ v

def pack (i : ℕ) : K.F.obj ((wings A).X i) →ₗ[R] Packets W (coat A) i :=
  LinearMap.pi fun v ↦ K.packOne A v i ∘ₗ K.F.map ((proj A v).f i)

lemma pack_apply (i : ℕ) (x) (v) :
    K.pack A i x v = K.packOne A v i (K.F.map ((proj A v).f i) x) := rfl

lemma pack_d (i : ℕ) (x) :
    K.pack A (i+1) (K.F.map ((wings A).d i) x) = Packets.d (K.pack A i x) := by
  funext v
  rw [K.pack_apply, Packets.d_apply, K.pack_apply, ← K.packOne_d]
  rw [← K.F.comp, ← K.F.comp]
  rfl

lemma pack_inj (i : ℕ) : Injective (K.pack A i) := by
  intro x y e
  apply K.F.detect (fun v ↦ (proj A v).f i) (fun _ h ↦ funext h)
  exact fun v ↦ (K.packOne_bijective A v i).1 (congrFun e v)

lemma pack_surj (i : ℕ) : Surjective (K.pack A i) := by
  intro y
  choose x hx using fun v ↦ (K.packOne_bijective A v i).2 (y v)
  obtain ⟨z,hz⟩ := K.F.pi_lift (X := fun v ↦ (fiber A v).X i) x
  exact ⟨z, funext fun v ↦ (congrArg (K.packOne A v i) (hz v)).trans (hx v)⟩

def spot {i : ℕ} (v : ↥S) (t : Row (AbsGal ℚ) (i+1)) :
    (wings A).X i →+ A :=
  (coord (fiberModule A v) ((roomy S).s v) t).comp ((proj A v).f i)

lemma pack_val (i : ℕ) (x) (v) (t) :
    (K.pack A i x v).val t = K.see (coat A).M (K.F.map (spot A v t) x) := by
  rw [spot, K.F.comp]
  rfl

lemma pack_map (f : GMod.Hom A B) (i : ℕ) (x) :
    K.pack B i (K.F.map (((roomy S).mapLocal f).f i) x) =
      Packets.map K.exact f.f (maps f) (K.pack A i x) := by
  funext v
  apply Subtype.ext
  funext t
  rw [Packets.map_apply, packet.map_apply, K.pack_val, K.pack_val]
  refine Eq.trans ?_ (K.nat (M := (coat A).M) (N := (coat B).M) f.f _)
  apply congrArg (K.see (coat B).M)
  exact K.F.cross _ _ (spot A v t) f.f (fun _ ↦ by rfl) x

lemma pack_loc_val (i : ℕ) (x) (v) (t) :
    (K.pack A i (K.F.map (((roomy S).loc A).f i) x) v).val t =
      K.see (coat A).M (K.F.out A (· * ·) i x
        (Row.map (GS.pi S) t)) := by
  rw [K.pack_val, ← K.F.comp]
  rfl

lemma pack_loc (i : ℕ) (x) :
    (K.pack A i (K.F.map (((roomy S).loc A).f i) x)).Global := by
  refine ⟨_, ?_, ?_, ?_, fun v ↦ funext (K.pack_loc_val A i x v)⟩
  · exact ((K.F.out_lc A (· * ·) x).comp (K.see (coat A).M)).comp_continuous
      (Row.continuous_map (map_continuous (GS.pi S)))
  · intro g t
    rw [Amp.row_cross, K.F.out_act]
    exact K.nat (M := (coat A).M) (N := (coat A).M) ((coat A).dye g) _
  · intro u v h
    rw [h]

lemma of_global (i : ℕ) (y) (h : (K.pack A i y).Global) :
    y ∈ Set.range (K.F.map (((roomy S).loc A).f i)) := by
  obtain ⟨g,lc,act,desc,e⟩ := h
  let z t := (K.see (coat A).M).symm (g t)
  obtain ⟨x,hx⟩ := K.F.out_global A (GS.pi S) (GS.surjective S) z
    (lc.comp (K.see (coat A).M).symm)
    (fun σ t ↦ (congrArg (K.see (coat A).M).symm (act σ t)).trans
      (K.nat_symm (M := (coat A).M) (N := (coat A).M) _ _))
    (fun _ _ he ↦ congrArg (K.see (coat A).M).symm (desc _ _ he))
  refine ⟨x,K.pack_inj A i (funext fun v ↦ Subtype.ext (funext fun t ↦ ?_))⟩
  rw [K.pack_loc_val, hx, e]
  exact (K.see (coat A).M).apply_symm_apply _

end Kit
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX
