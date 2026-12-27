module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Economy

/-!
# Balanced projective coordinates
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard

open P2 Geo Tape Real Filter Common

variable {O : Type} [CommRing O] {n g : ℕ} {M : Sketch O n}

namespace Tape

variable {K : Level} {v : Place K} {r s c d : ℝ}

structure Normal (v : Place K) (x : Fin n → K) : Prop where
  le (j) : v.abs (x j) ≤ 1
  max : ∃ j, v.abs (x j) = 1


lemma normalize (v : Place K) (x : Fin n → K) (j : Fin n) (hx : x j ≠ 0) :
    ∃ t, t ≠ 0 ∧ Normal v (t • x) ∧ v.abs t ≤ v.abs ((x j)⁻¹) := by
  obtain ⟨m,_,h⟩ := Finset.exists_max_image Finset.univ (fun j => v.abs (x j))
    ⟨j,Finset.mem_univ _⟩
  have hj := v.abs.pos hx
  have hm := hj.trans_le (h j (Finset.mem_univ _))
  refine ⟨(x m)⁻¹,inv_ne_zero (v.abs.pos_iff.mp hm), ⟨?_,m,?_⟩,?_⟩
  · intro k
    rw [Pi.smul_apply,smul_eq_mul,map_mul,map_inv₀, inv_mul_le_iff₀ hm,mul_one]
    exact h k (Finset.mem_univ _)
  · rw [Pi.smul_apply, smul_eq_mul,map_mul,map_inv₀, inv_mul_cancel₀ hm.ne']
  · rw [map_inv₀,map_inv₀]
    simpa [one_div] using one_div_le_one_div_of_le hj (h j (Finset.mem_univ _))


structure Balanced (v : Place K) (r : ℝ) (a : Fin n → Tape g K) : Prop where
  normal : Normal v (tip ∘ a)
  gauge (j) : Gauge v r (a j) (cap v)

def Settled (v : Place K) (r d : ℝ) (a : Fin n → Tape g K) : Prop :=
  ∃ t : K, t ≠ 0 ∧ v.abs t ≤ exp d ∧ Balanced v r (ink (g := g) t • a)

variable {i : O →+* Tape g K} {a : Fin n → Tape g K} {x : M.G.pt i}

/-- Point admits balanced coordinates. -/
def Holds (M : Sketch O n) (v : Place K) (r : ℝ) (x : M.G.pt i) : Prop :=
  ∃ a, M.Coords x a ∧ Balanced v r a


lemma Balanced.shrink (h : Balanced v r a) (e : r ≤ s) : Balanced v s a :=
  ⟨h.normal, fun j => (h.gauge j).shrink e⟩

lemma Holds.shrink (h : Holds M v r x) (e : r ≤ s) : Holds M v s x := by
  obtain ⟨a,hx,ha⟩ := h
  exact ⟨a,hx,ha.shrink e⟩

lemma Settled.mono (h : Settled v r c a) (e : r ≤ s) (f : c ≤ d) : Settled v s d a := by
  obtain ⟨t,h₁,h₂,h₃⟩ := h
  exact ⟨t,h₁,h₂.trans (exp_le_exp.mpr f),h₃.shrink e⟩


lemma Settled.holds (h : Settled v r d a) (hx : M.Coords x a) : Holds M v r x := by
  obtain ⟨t,ht,_,h⟩ := h
  exact ⟨_,hx.smul ((isUnit_iff_ne_zero.mpr ht).map ink),h⟩


lemma settle (hd : 0 ≤ d) (ha : ∀ i, Gauge v (r+d) (a i) d)
    (j : Fin n) (hj : tip (a j) ≠ 0) (hi : v.abs ((tip (a j))⁻¹) ≤ exp d) :
    Settled v (r + 3*d) d a := by
  obtain ⟨t,ht,hn,h⟩ := normalize v (tip ∘ a) j hj
  rw [show t • (tip ∘ a) = tip ∘ ((ink (g := g) t) • a) by ext; simp] at hn
  refine ⟨t,ht,h.trans hi,hn,fun i => ?_⟩
  have hg : Gauge v (r+d) ((ink (g := g) t • a) i) (d+d) :=
    (Gauge.const (h.trans hi)).mul (ha i)
  rw [← zero_add (cap v)]
  exact hg.tighten (by rw [exp_zero]; exact hn.le i) (by linarith) (by linarith)


lemma exists_normal (v : Place K) {i : O →+* K} (x : M.G.pt i) :
    ∃ a, M.Coords x a ∧ Normal v a := by
  obtain ⟨a,ha⟩ := M.exists_coords x
  obtain ⟨j,hj⟩ := ha.exists_unit
  obtain ⟨t,h,n,_⟩ := normalize v a j hj.ne_zero
  exact ⟨_,ha.smul (isUnit_iff_ne_zero.mpr h),n⟩


lemma holds_constant (v : Place K) (r : ℝ) {i : O →+* K} (x : M.G.pt i) :
    Holds M v r (M.G.map (g := (ink (g := g)).comp i) ink rfl x) := by
  obtain ⟨a,ha,norm⟩ := exists_normal v x
  refine ⟨_, ha.map ink rfl,?_,fun j => ?_⟩
  · rwa [show tip ∘ ink (g := g) ∘ a = a by ext; simp]
  · exact Gauge.const ((norm.le j).trans (one_le_exp (cap_nonneg _)))

end Tape


namespace Watch
open Common.Ultra

variable {K : ℕ → Level} {W : Watch K}


lemma settles {a : ∀ k, Fin n → Tape g (K k)} (A : Fin n → W.vault g)
    (ea : ∀ j, skyline (fun k => a k j) = (A j).val)
    (unit : ∃ j, IsUnit (A j)) :
    ∃ d, W.ok d ∧ ∀ᶠ k in horizon, ∀ v, W.sees k v →
      Settled v (W.r k + d k v) (d k v) (a k) := by
  obtain ⟨j,hj⟩ := unit
  obtain ⟨b,hb,eb⟩ := repr_paid (Ring.inverse (A j))
  have hm : ∀ᶠ k in horizon, a k j * b k = 1 := by
    change ∀ᶠ k in horizon, ((fun k => a k j) * b) k = (1 : ∀ k, Tape g (K k)) k
    apply (mk_eq _).mp
    change skyline _ = skyline _
    rw [map_mul,map_one,ea,eb]
    exact congrArg Subtype.val (Ring.mul_inverse_cancel _ hj)
  let f : Option (Fin n) → ∀ k, Tape g (K k)
    | some i => fun k => a k i
    | none => b
  have hf : ∀ i, W.Paid (f i)
    | some i => skyline_mem.mp ((ea i).symm ▸ (A i).property)
    | none => hb
  obtain ⟨d,hd,h⟩ := together hf
  refine ⟨3 • d,W.nsmul 3 hd.1,?_⟩
  filter_upwards [hm,h] with k h₁ hk v hv
  have e : tip (a k j) * tip (b k) = 1 := by rw [← map_mul,h₁,map_one]
  simp only [Pi.smul_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_ofNat]
  have hne : tip (a k j) ≠ 0 := by intro z; rw [z,zero_mul] at e; exact zero_ne_one e
  refine (settle (hd.nn k v) (fun i => hk v hv (some i)) j hne ?_).mono le_rfl
    (by linarith [hd.nn k v])
  rw [inv_eq_of_mul_eq_one_right e]
  exact (hk v hv none).bound_tip


variable {i : ∀ k, O →+* Tape g (K k)}

def Backing (W : Watch K) (i : ∀ k, O →+* Tape g (K k)) : Prop :=
  ∀ z : O, W.Paid (fun k => i k z)

namespace Backing

def hub (h : W.Backing i) : O →+* W.vault g :=
  (base horizon i).codRestrict _ fun z => skyline_mem.mpr (h z)

lemma compat (h : W.Backing i) : (W.vault g).subtype.comp h.hub = base horizon i := rfl


open Sketch

def Cheap (h : W.Backing i) (x : ∀ k, M.G.pt (i k)) : Prop :=
  ∃ X, M.G.map _ h.compat X = vista x

variable (h : W.Backing i) {x y : ∀ k, M.G.pt (i k)} {a : ∀ k, Fin n → Tape g (K k)}


lemma from_coords (hx : ∀ k, M.Coords (x k) (a k))
    (A : Fin n → W.vault g) (ea : ∀ j, skyline (fun k => a k j) = (A j).val)
    (unit : ∃ j, IsUnit (A j)) :
    ∃ X, M.G.map _ h.compat X = vista x ∧ M.Coords X A := by
  refine descend _ (W.vault g).subtype_injective h.compat _ _ ?_ unit
  have e := vista_coords hx
  rw [funext ea] at e
  exact e


variable {h}

lemma Cheap.add (hx : h.Cheap x) (hy : h.Cheap y) :
    h.Cheap (fun k => x k + y k) := by
  obtain ⟨X,e⟩ := hx
  obtain ⟨Y,f⟩ := hy
  exact ⟨X+Y,by rw [map_add,e,f,vista_add]⟩


variable [IsLocalRing (W.vault g)]


lemma Cheap.holds (hx : h.Cheap x) :
    ∃ d, W.ok d ∧ ∀ᶠ k in horizon, ∀ v, W.sees k v →
      Holds M v (W.r k + d k v) (x k) := by
  obtain ⟨X,e⟩ := hx
  obtain ⟨A,hA⟩ := M.exists_coords X
  choose a _ ea using fun j => repr_paid (A j)
  let v := fun k j => a j k
  have hv : ∀ᶠ k in horizon, M.Coords (x k) (v k) := by
    apply coords_of_vista
    rw [← e,funext ea]
    exact hA.map _ h.compat
  obtain ⟨d,hd,h'⟩ := settles (a := v) A ea hA.exists_unit
  refine ⟨d,hd,?_⟩
  filter_upwards [hv,h'] with k hk hk' w hw
  exact (hk' w hw).holds hk


variable [IsLocalHom (W.vault g).subtype]


variable {P : M.Pins g}

lemma Cheap.paid_coord (hy : h.Cheap y) (gy : ∀ k, P.Here (y k)) (j) :
    W.Paid (fun k => P.coord (y k) j) := by
  obtain ⟨Y,eY⟩ := hy
  have hY : P.Here Y := (Pins.here_map_iff _ h.compat).mp
    (by rw [eY]; exact Pins.vista_here gy)
  rw [← skyline_mem, ← Pins.coord_vista gy, ← eY, ← Pins.map_coord hY]
  exact (P.coord Y j).property


lemma Cheap.follows [IsNoetherianRing O]
    (hy : h.Cheap y) (gy : ∀ k, P.Good (y k)) (gx : ∀ k, P.Here (x k))
    (e : ∀ k, M.G.map (g := tip.comp (i k)) tip rfl (x k) = M.G.map tip rfl (y k))
    (t : ∀ j, W.Paid (fun k => P.coord (x k) j)) :
    h.Cheap x := by
  obtain ⟨Y,eY⟩ := hy
  have hY : P.Good Y := (Pins.good_map_iff _ h.compat).mp
    (by rw [eY]; exact Pins.vista_good gy)
  let u := fun j => (t j).file
  let q := W.residue g
  let p := q.rangeRestrict
  have hp : p.comp h.hub = _ := rfl
  have ue (j) : (W.vault g).subtype (u j) = P.coord (vista x) j :=
    (Pins.coord_vista gx j).symm
  have w : tipMap.comp (base horizon i) = _ :=
    map_base horizon (fun _ => tip) (a := i) (fun _ => rfl)
  have eq : M.G.map _ w (vista x) = M.G.map _ w (M.G.map _ h.compat Y) := by
    rw [eY]
    unfold tipMap at *
    rw [map_vista (h := fun _ => rfl),map_vista (h := fun _ => rfl),funext e]
  have tu (j) : p (u j) = P.coord (M.G.map p hp Y) j := by
    rw [← Pins.map_coord hY.here]
    apply Subtype.ext
    change tipMap ((W.vault g).subtype (u j)) =
      tipMap ((W.vault g).subtype (P.coord Y j))
    rw [ue, Pins.map_coord hY.here _ h.compat, Pins.map_coord (Pins.vista_here gx) _ w,
      Pins.map_coord (hY.map _ h.compat).here _ w, eq]
  obtain ⟨X,eX,gX,tX⟩ := Pins.Good.lift p hp (W.hensel g) (hY.map p hp) u tu
  have wp : q.range.subtype.comp (p.comp h.hub) = _ := w
  have ef : M.G.map _ w (M.G.map _ h.compat X) =
      M.G.map _ w (M.G.map _ h.compat Y) := by
    have := congrArg (M.G.map _ wp) eX
    rw [GS.map_map,GS.map_map] at this ⊢
    exact this
  refine ⟨X,Pins.Good.unique _ w (P := P) ?_ (ef.trans eq.symm) ?_⟩
  · rw [ef]; exact (hY.map _ h.compat).map _ w
  · ext1 j
    rw [← Pins.map_coord gX,tX,ue]

end Backing
end Watch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
