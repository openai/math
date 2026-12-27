module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Balance

/-!
# Price of local operations
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard

open P2 Geo Tape Real Filter Common

variable {O : Type} [CommRing O] {n g : ℕ} {M : Sketch O n}

namespace Tape

abbrev tapeBase (g : ℕ) {K : Level} (i : O →+* K) := (ink (g := g)).comp i


/-- Local operations: addition and applying duplication polynomials. -/
def Premium (M : Sketch O n) (g : ℕ) {K : Level}
    (i : O →+* K) (v : Place K) (d : ℝ) : Prop :=
  ∀ (r : ℝ) (x y : M.G.pt (tapeBase g i))
    (a b : Fin n → Tape g K), M.Coords x a → M.Coords y b →
    Balanced v r a → Balanced v r b →
    Holds M v (r+d) (x+y) ∧ Settled v (r+d) d (M.jump 1 (tapeBase g i) a)


structure Cover {K : Level} (S : Set O) (i : O →+* K)
    (v : Place K) (L : ℝ) : Prop where
  cap_le : cap v ≤ L
  le (z : O) (hz : z ∈ S) : v.abs (i z) ≤ exp L

end Tape

namespace Watch

open Ultra Sketch

variable {K : ℕ → Level} {W : Watch K}


lemma backing_of_gen {i : ∀ k, O →+* Tape g (K k)}
    (S : Set O) (gen : Subring.closure S = ⊤)
    (h : ∀ z ∈ S, W.Paid (fun k => i k z)) : W.Backing i := by
  have hsub : Subring.closure S ≤ (W.vault g).comap (base horizon i) :=
    Subring.closure_le.mpr fun z hz => skyline_mem.mpr (h z hz)
  rw [gen] at hsub
  exact fun z => skyline_mem.mp (hsub (show z ∈ _ from trivial))


lemma jump_map {R T : Type} [CommRing R] [CommRing T] (s)
    {i : O →+* R} {j : O →+* T} (p : R →+* T) (h : p.comp i = j) (a) (r) :
    p (M.jump s i a r) = M.jump s j (p ∘ a) r := by
  subst j
  exact MvPolynomial.eval₂_comp_left _ _ _ _


lemma jump_skyline (s) (i : ∀ k, O →+* Tape g (K k))
    (a : ∀ k, Fin n → Tape g (K k)) (j) :
    skyline (fun k => M.jump s (i k) (a k) j) =
    M.jump s (base horizon i) (fun r => skyline fun k => a k r) j := by
  have h (k) : (Pi.evalRingHom _ k).comp (RingHom.pi i) = i k := rfl
  rw [show (fun k => M.jump s (i k) (a k) j) =
    M.jump s (RingHom.pi i) (fun r k => a k r) j from
      funext fun k => (jump_map (M := M) s _ (h k) (fun r k => a k r) j).symm]
  exact jump_map (i := RingHom.pi i) (j := base horizon i) s skyline rfl _ _


structure Station (K : ℕ → Level) where
  v : ∀ k, Place (K k)
  L : ℕ → ℝ
  cap_le (k) : cap (v k) ≤ L k
  r : ℕ → ℝ

namespace Station

variable (S : Station K)

lemma nn (k) : 0 ≤ S.L k := (cap_nonneg _).trans (S.cap_le k)

def basic (k : ℕ) : Tariff (K k) := Finsupp.single (S.v k) (S.L k)

lemma basic_eq (k) : S.basic k (S.v k) = S.L k := Finsupp.single_eq_same

lemma basic_nn : 0 ≤ S.basic := by
  classical
  intro k v
  change 0 ≤ S.basic k v
  rw [basic,Finsupp.single_apply]
  split
  · exact S.nn _
  · exact le_rfl

def watch : Watch K where
  r := S.r
  sees k v := v = S.v k
  ok d := 0 ≤ d ∧ ∃ C : ℝ, ∀ k, d k (S.v k) ≤ C * S.L k
  zero := ⟨le_rfl,0,by simp⟩
  add := by
    rintro _ _ ⟨ha,C,h⟩ ⟨hb,D,h'⟩
    refine ⟨add_nonneg ha hb,C+D,fun k => ?_⟩
    rw [add_mul]
    exact add_le_add (h k) (h' k)
  pos := And.left
  safety := by
    refine ⟨S.basic, ⟨S.basic_nn,1,by simp [basic_eq]⟩,?_⟩
    rintro k _ rfl
    rw [basic_eq]
    exact S.cap_le k


lemma ok : S.watch.ok S.basic := ⟨S.basic_nn,1,by simp [basic_eq]⟩


lemma unit_if {x : S.watch.vault g} {a} (e : skyline a = x.val)
    (h : ∀ᶠ k in horizon, exp (-cap (S.v k)) ≤ (S.v k).abs (tip (a k))) : IsUnit x := by
  refine isUnit_vault x e S.ok ?_
  filter_upwards [h] with k hk
  have hp := (exp_pos _).trans_le hk
  refine ⟨(S.v k).abs.pos_iff.mp hp,?_⟩
  rintro _ (rfl : _ = S.v k)
  rw [basic_eq,map_inv₀]
  refine le_trans ?_ (exp_le_exp.mpr (S.cap_le k))
  rwa [exp_neg, inv_le_comm₀ (exp_pos _) hp] at hk


private lemma split_one {K : Level} (v : Place K) (x y : K) (h : x+y=1) :
    exp (-cap v) ≤ v.abs x ∨ exp (-cap v) ≤ v.abs y := by
  rw [← le_max_iff]
  cases v with
  | finite w =>
    have := w.isNonarchimedean_abs x y
    rw [h,map_one] at this
    rw [cap,neg_zero,exp_zero]
    exact this
  | infinite w =>
    have := (Place.infinite w).abs.add_le x y
    rw [h,map_one] at this
    rw [cap,exp_neg]
    have he : (exp 1)⁻¹ ≤ 1/2 := by
      rw [one_div,inv_le_inv₀ (exp_pos _) (by norm_num)]
      linarith [add_one_le_exp 1]
    rw [le_max_iff]; by_contra! e
    linarith [e.1,e.2]


instance : IsLocalRing (S.watch.vault g) where
  isUnit_or_isUnit_of_add_one := by
    intro x y h
    obtain ⟨a,_,e⟩ := repr_paid x
    obtain ⟨b,_,f⟩ := repr_paid y
    have h' : skyline (a+b) = skyline 1 := by
      rw [map_add,e,f,map_one]
      exact congrArg Subtype.val h
    refine Or.imp (S.unit_if e) (S.unit_if f) ?_
    apply Ultrafilter.eventually_or.mp
    filter_upwards [(mk_eq _).mp h'] with k hk
    change a k + b k = 1 at hk
    exact split_one _ _ _ (by rw [← map_add,hk,map_one])


lemma backing {T : Set O} (gen : Subring.closure T = ⊤)
    {i : ∀ k, O →+* K k} (hc : ∀ k, Cover T (i k) (S.v k) (S.L k)) :
    S.watch.Backing (fun k => tapeBase g (i k)) := by
  refine backing_of_gen T gen (fun z hz => ⟨_,S.ok,.of_forall ?_⟩)
  rintro k _ (rfl : _ = S.v k)
  rw [basic_eq]
  exact Gauge.const ((hc k).le z hz)


lemma eventually_some {I : Type*} [Finite I] {p : ℕ → I → Prop}
    (h : ∀ k, ∃ i, p k i) : ∃ i, ∀ᶠ k in horizon, p k i := by
  by_contra! hp
  have h' : ∀ᶠ k in horizon, ∀ i, ¬p k i :=
    eventually_all.mpr hp
  obtain ⟨k,hk⟩ := h'.exists
  obtain ⟨i,hi⟩ := h k
  exact hk i hi


variable {i : ∀ k, O →+* Tape g (K k)} (h : S.watch.Backing i)
    {x y : ∀ k, M.G.pt (i k)} {a b : ∀ k, Fin n → Tape g (K k)}

lemma unpack (hx : ∀ k, M.Coords (x k) (a k))
    (ha : ∀ k, Balanced (S.v k) (S.r k) (a k)) :
    h.Cheap x ∧ ∃ d, S.watch.ok d ∧ ∀ᶠ k in horizon,
        Settled (S.v k) (S.r k + d k (S.v k)) (d k (S.v k)) (M.jump 1 (i k) (a k)) := by
  have paid j : S.watch.Paid (fun k => a k j) := by
    refine ⟨_,S.ok,.of_forall ?_⟩
    rintro k _ (rfl : _ = S.v k)
    rw [basic_eq]
    exact (((ha k).gauge j).shrink (le_add_of_nonneg_right (S.nn k))).mono (S.cap_le k)
  let A := fun j => (paid j).file
  obtain ⟨j,hj⟩ := eventually_some fun k => (ha k).normal.max
  have unit : IsUnit (A j) := by
    refine S.unit_if (a := fun k => a k j) rfl ?_
    filter_upwards [hj] with k hk
    rw [Function.comp_apply] at hk
    rw [hk]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (cap_nonneg _))
  obtain ⟨X,eX,c⟩ := h.from_coords hx A (fun _ => rfl) ⟨j,unit⟩
  have ea r : skyline (fun k => M.jump 1 (i k) (a k) r) =
      (M.jump 1 h.hub A r).val := by
    rw [jump_skyline]
    exact (jump_map 1 _ h.compat A r).symm
  obtain ⟨d,hd,settled⟩ := settles _ ea (c.jump 1).exists_unit
  exact ⟨⟨X,eX⟩,d,hd,settled.mono fun k hk => hk _ rfl⟩


lemma eventual {d} (hd : S.watch.ok d) :
    ∀ᶠ k in horizon, d k (S.v k) ≤ (k+1 : ℝ) * S.L k := by
  obtain ⟨C,hC⟩ := hd.2
  filter_upwards [horizon_le (eventually_ge_atTop ⌈C⌉₊)] with k hk
  have := (Nat.ceil_le.mp hk)
  exact (hC k).trans (mul_le_mul_of_nonneg_right (by linarith) (S.nn k))


include h in
lemma uniform (hx : ∀ k, M.Coords (x k) (a k)) (hy : ∀ k, M.Coords (y k) (b k))
    (ha : ∀ k, Balanced (S.v k) (S.r k) (a k))
    (hb : ∀ k, Balanced (S.v k) (S.r k) (b k)) :
    ∃ k, let d := ((k:ℕ)+1 : ℝ) * S.L k
      Holds M (S.v k) (S.r k + d) (x k+y k) ∧
      Settled (S.v k) (S.r k + d) d (M.jump 1 (i k) (a k)) := by
  obtain ⟨cx,d,hd,settled⟩ := S.unpack h hx ha
  obtain ⟨f,hf,holds⟩ := (cx.add (S.unpack h hy hb).1).holds
  apply Filter.Eventually.exists (f := horizon)
  filter_upwards [holds,settled,S.eventual hd,S.eventual hf] with k H J hj hh
  exact ⟨(H _ rfl).shrink (by gcongr; exact le_rfl), J.mono (by gcongr) hj⟩


end Station
end Watch


namespace Tape

lemma uniform_premium (M : Sketch O n) (g : ℕ)
    (S : Set O) (gen : Subring.closure S = ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Level) (i : O →+* K) v L,
      Cover S i v L → Premium M g i v (C*L) := by
  by_contra! fail
  choose K i v L cov bad using fun k : ℕ => fail (k+1) (by positivity)
  unfold Premium at bad
  push Not at bad
  choose r x y a b hx hy ha hb fail' using bad
  let W : Watch.Station K := ⟨v,L,fun k => (cov k).cap_le,r⟩
  obtain ⟨k,H,J⟩ := W.uniform (W.backing gen cov) hx hy ha hb
  exact fail' k H J


variable {K : Level} {i : O →+* K} {v : Place K} {r d : ℝ}
    {x y : M.G.pt (tapeBase g i)}

lemma Premium.add (p : Premium M g i v d)
    (hx : Holds M v r x) (hy : Holds M v r y) : Holds M v (r+d) (x+y) := by
  obtain ⟨a,hx,ha⟩ := hx
  obtain ⟨b,hy,hb⟩ := hy
  exact (p r x y a b hx hy ha hb).1


def swell : ℕ → ℕ
  | 0 => 0
  | s+1 => 1 + 4*swell s

lemma Premium.iter (p : Premium M g i v d)
    {a} (hx : M.Coords x a) (ha : Balanced v r a) (s : ℕ) :
    Settled v (r+s*d) (swell s*d) (M.jump s (tapeBase g i) a) := by
  let I := tapeBase g i
  induction s with
  | zero =>
    refine ⟨1,one_ne_zero,by simp [swell],?_⟩
    simpa
  | succ s ih =>
    obtain ⟨t,ht,hle,bal⟩ := ih
    have c := (hx.jump s).smul ((isUnit_iff_ne_zero.mpr ht).map (ink (g := g)))
    obtain ⟨u,hu,hule,bal'⟩ := (p _ _ _ _ _ c c bal bal).2
    refine ⟨u * t^4, mul_ne_zero hu (pow_ne_zero _ ht), ?_,?_⟩
    · rw [map_mul,map_pow,swell]
      push_cast
      rw [show (1+4*(swell s:ℝ))*d = d+(4:ℕ)*(swell s*d) by push_cast; ring,
        exp_add,exp_nat_mul]
      gcongr
    · have e : M.jump 1 I (M.jump s I a) = M.jump (s+1) I a := by
        ext1 j
        rw [show 1 = 0+1 from rfl,M.jump_succ,M.jump_zero,M.jump_succ]
      rw [M.jump_smul,e] at bal'
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,map_mul,map_pow,mul_smul]
      exact bal'

end Tape
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard
