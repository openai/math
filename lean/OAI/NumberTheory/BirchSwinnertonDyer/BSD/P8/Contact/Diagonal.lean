module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Book
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Formal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Congruence.Congruence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori

/-!
# Diagonal values and division

Using n-division points gives diagonal trace tuples locally.
When we have such a division in our integral model, we can
use the contact product to get a diagonal value (an entry
with an nth power removed): a unit given by a stamp, with
a possible denominator tracking the collision of distinct
marks. We also record results ensuring that we have division
points even at wild primes, for the applications.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact

open BSD.Common Cubic CategoryTheory AlgebraicGeometry

variable {V : WeierstrassCurve ℤ} {S T K : Type}
variable [CommRing S] [CommRing T] [Field K]
variable {E : EC ℚ} {P : Biext E.toGS E.toGS}
variable {n : ℕ}

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Flag

namespace Book

variable (B : Book V E P) [Algebra ℚ K] {y z : Mark V}
variable {a : ℤ →+* S} {x : (sm V).pt a} {D : Flag}

def Diagonal (n : ℕ) [NeZero n] (y z : Mark V) (u : Kˣ) : Prop :=
  ∃ x, n • x = E.extend ℚ K (B.pt y) ∧
    ∃ r : Kˣ, B.entry (fun _ : ZMod n => x) y z = u * r^n

lemma diagonal_remove [NeZero n] {k : ℤ →+* K} {x : (sm V).pt k}
    (e : n • x = y.over k) (r : Kˣ) {u}
    (h : B.Q.entry (fun _ : ZMod n => x) (y.over k) (z.over k) = u * r^n) :
    B.Diagonal n y z u := by
  obtain rfl := Subsingleton.elim k (via K)
  refine ⟨(B.decode K).symm x, ?_, r, ?_⟩
  · apply (B.decode K).injective
    rw [map_nsmul, AddEquiv.apply_symm_apply, e, B.decode_pt]
  simp only [entry, AddEquiv.apply_symm_apply]
  exact h

lemma diagonal [NeZero n] (i : S →+* K) (e : n • x = y.over a)
    (h : On x (z.over a) (tab D)) (g : On (y.over a) (z.over a) (tab here)) :
    B.Diagonal n y z (
      Units.map i.toMonoidHom (B.Q.stampAt n x (y.over a) (z.over a) D) /
        here.loss (z.over (via K) - y.over (via K))) := by
  let r : i.comp a = via K := Subsingleton.elim ..
  let x' := (sm V).map i r x
  have nx' : n • x' = y.over (via K) := by unfold x'; rw [← map_nsmul, e, Mark.map]
  refine B.diagonal_remove nx' (D.loss (z.over (via K) - x')) ?_
  have s : Units.map i.toMonoidHom (B.Q.stampAt n x (y.over a) (z.over a) D) =
      B.Q.stampAt n x' (y.over (via K)) (z.over (via K)) D :=
    Units.ext (by simpa using B.Q.map_stampAt e h g i r)
  rw [s]
  exact B.Q.entry_stampAt nx' (by simpa using h.map i r) (by simpa using g.map i r)

lemma diagonal_self [NeZero n] (i : S →+* K) (e : n • x = y.over a)
    (g : On x (y.over a) (tab D)) :
    B.Diagonal n y y
      (Units.map i.toMonoidHom (B.Q.stampAt n x (y.over a) (y.over a) D)) := by
  simpa only [sub_self, loss_zero, div_one] using B.diagonal i e g (.diag (y.aff a))

lemma diagonal_mixed [NeZero n] (d : z.pt ℚ ≠ y.pt ℚ) (i : S →+* K) (e : n • x = y.over a)
    (g : On x (z.over a) (tab D)) (j : Near (z.over a - y.over a))
    (u : Kˣ) (hu : i (t (z.over a - y.over a)) = u) :
    B.Diagonal n y z
      (Units.map i.toMonoidHom (B.Q.stampAt n x (y.over a) (z.over a) D) / u) := by
  have o := On.of_aff (d := here) (y.aff a) (z.aff a) j
  have r : i.comp a = via K := Subsingleton.elim ..
  have o' : On (y.over (via K)) (z.over (via K)) (tab here) := by simpa using o.map i r
  have val := o'.diff.loss_val (y.disjoint z d _)
  rw [j.map_t i r, map_sub, Mark.map, Mark.map] at hu
  rw [← show here.loss _ = u from Units.ext (val.trans hu)]
  exact B.diagonal i e g o

lemma over_divisible (i : S →+* K) (e : n • x = y.over a) :
    ∃ t, n • t = E.extend ℚ K (B.pt y) := by
  obtain ⟨L⟩ := B.read (i.comp a)
  rw [← L.point, ← y.map i rfl, ← e, map_nsmul, map_nsmul]
  exact ⟨_,rfl⟩

variable {F : Type} [Field F]

lemma aff_of_mul [IsLocalRing S] (j : S →+* F) [IsLocalHom j] (e : n • x = y.over a) :
    Aff x := by
  apply aff_of_residue j rfl
  rw [aff_iff]
  intro hx
  exact (y.aff (j.comp a)).ne (by rw [← y.map j rfl, ← e, map_nsmul,hx,smul_zero])

lemma diagonal_ratio [NeZero n] [IsLocalRing S] (i : S →+* K) (e : n • x = y.over a)
    (j : S →+* F) [IsLocalHom j] {b : ℤ →+* F} (r : j.comp a = b)
    (w : (sm V).pt b) (m : (sm V).map j r x = w) :
    ∃ s : Sˣ, B.Diagonal n y y (Units.map i.toMonoidHom s) ∧
      ContactRatio (W := V.map b) n w (y.over b) (j s) := by
  have h : On x (y.over a) (tab (spot (y.over b - w))) :=
    .of_aff (aff_of_mul j e) (y.aff _) (contains_spot_residue j r (by rw [map_sub,Mark.map,m]))
  refine ⟨_,B.diagonal_self i e h,?_⟩
  rw [B.Q.map_stampAt e h (.diag (y.aff _)) j r, Mark.map,m]
  have nw : n • w = y.over b := by rw [← m,← map_nsmul,e,Mark.map]
  exact (B.Q.base b).contactRatio nw (y.aff b)

variable [IsLocalRing S] [IsLocalRing T]

lemma collision_near (j : S →+* T) [IsLocalHom j] {b : ℤ →+* T} (_ : j.comp a = b)
    (m : z.over b = y.over b) :
    Near (z.over a - y.over a) := by
  let k := IsLocalRing.residue T
  apply near_of_residue (k.comp j) (Subsingleton.elim _ (k.comp b))
  rw [map_sub, Mark.map, Mark.map, ← z.map k rfl, ← y.map k rfl,m,sub_self]
  exact near_zero

omit [IsLocalRing S] in
lemma t_ne (d : z.pt ℚ ≠ y.pt ℚ) (i : S →+* K) (h : Near (z.over a - y.over a)) :
    i (t (z.over a - y.over a)) ≠ 0 := by
  rw [h.map_t i rfl]
  exact ((h.map i rfl).unit (by rw [map_sub,Mark.map,Mark.map]; exact y.disjoint z d _)).ne_zero

/-- Near contact to arbitrary precision. The two diagonal values
have the same numerator modulo the level. -/
lemma diagonal_collision [NeZero n] (d : z.pt ℚ ≠ y.pt ℚ)
    (i : S →+* K) (e : n • x = y.over a)
    (j : S →+* T) [IsLocalHom j] {b : ℤ →+* T} (r : j.comp a = b)
    (m : z.over b = y.over b)
    (u : Kˣ) (hu : i (t (z.over a - y.over a)) = u) :
    ∃ s t : Sˣ, j s = j t ∧ B.Diagonal n y y (Units.map i.toMonoidHom s) ∧
      B.Diagonal n y z (Units.map i.toMonoidHom t / u) := by
  let k := IsLocalRing.residue T
  let l := k.comp j
  let s : l.comp a = k.comp b := Subsingleton.elim ..
  let f := spot (y.over (k.comp b) - (sm V).map l s x)
  have both (w : Mark V) (c : w.over b = y.over b) : On x (w.over a) (tab f) :=
    .of_aff (aff_of_mul l e) (w.aff _) (contains_spot_residue l s (by
      rw [map_sub,w.map, ← w.map k rfl,c,Mark.map]))
  have h := collision_near j r m
  refine ⟨_,_,?_,B.diagonal_self i e (both y rfl),
    B.diagonal_mixed d i e (both z m) h u hu⟩
  rw [B.Q.map_stampAt e (both y rfl) (.diag (y.aff _)) j r,
      B.Q.map_stampAt e (both z m) (.of_aff (y.aff _) (z.aff _) h) j r,
      Mark.map,Mark.map,m]

end Book

/-!
# Precision of division on the smooth group

If c ≥ 1 (and c ≥ 2 when p divides n), then knowledge of an
n-division modulo p^(c+vₚ(n)) suffices: we get a true division
with the same class modulo p^c. In the tame case this is just
étale lifting at level c. In the wild case we also use the formal
logarithm.
-/

open Neron

variable (p : Nat.Primes)

abbrev O := LocalInt ℚ_[p]
abbrev inc := algebraMap (O p) ℚ_[p]
abbrev incU := Units.map (inc p).toMonoidHom

def modP : O p →+* ZMod p.val := PadicInt.toZMod
instance : IsLocalHom (modP p) := by
  change IsLocalHom (PadicInt.toZMod (p := p.val))
  rw [PadicInt.toZMod_eq_residueField_comp_residue]
  infer_instance

abbrev Level (c : ℕ) := GS.TruncRing p c (O p)
abbrev cut (c : ℕ) := algebraMap (O p) (Level p c)
abbrev ink (c : ℕ) := (cut p c).comp (algebraMap ℤ (O p))

lemma complete : IsAdicComplete (Ideal.span {(p.val : O p)}) (O p) :=
  FormalBase.complete

attribute [local instance] complete

lemma level_local {c} (h : 0 < c) : IsLocalRing (Level p c) := Congruence.isLocal _ h

lemma cut_local {c} (h : 0 < c) : IsLocalHom (cut p c) := by
  have := level_local p h
  exact IsLocalHom.of_surjective _ (Congruence.mk_surjective _ _)

lemma vanishes {c D : ℕ} (h : p.val ^ c ∣ D) : (D : Level p c) = 0 := by
  rw [← map_natCast (cut p c)]
  apply (Congruence.mk_eq_zero _ _ _).mpr
  rw [← Nat.cast_pow]; exact Nat.cast_dvd_cast h

lemma integral_unit (h : ¬ p.val ∣ n) : IsUnit (n : O p) := by
  rw [← isUnit_map_iff (modP p),map_natCast,isUnit_iff_ne_zero]
  exact mt (ZMod.natCast_eq_zero_iff ..).mp h

def depth (n c : ℕ) := c + n.factorization p.val

structure Thick (n c : ℕ) : Prop where
  pos : 0 < c
  wild : p.val ∣ n → 2 ≤ c

section

variable {c : ℕ} (G : GS (O p)) [G.IsSmooth]

lemma tame (hp : ¬ p.val ∣ n) (hc : 0 < c) (y : G.pts (O p))
    (w : G.pts (Level p c)) (e : n • w = G.reducePow p c y) :
    ∃ x, n • x = y ∧ G.reducePow p c x = w :=
  (Congruence.nsmul_lift G _ hc (integral_unit p hp) y w e.symm).exists

lemma thick_zero [NeZero n] (hc : Thick p n c)
    (y : G.pts (O p)) (e : G.reducePow p (depth p n c) y = 0) :
    ∃ x, n • x = y ∧ G.reducePow p c x = 0 := by
  by_cases hp : ¬ p.val ∣ n
  · rw [depth,Nat.factorization_eq_zero_of_not_dvd hp,add_zero] at e
    exact tame p G hp hc.pos y 0 (by rw [smul_zero,e])
  have hc' := hc.wild (not_not.mp hp)
  have d : 2 ≤ depth p n c := hc'.trans (Nat.le_add_right ..)
  obtain ⟨z,rfl⟩ : y ∈ (G.formalExp p d).range := by rw [G.formalExp_range]; exact e
  obtain ⟨x,hx,x0⟩ := tame p G (Nat.not_dvd_ordCompl p.prop (NeZero.ne n)) hc.pos
    (G.formalExp p hc' z) 0 (by simp)
  refine ⟨x,?_,x0⟩
  calc n • x = p.val ^ n.factorization p.val • ((n / p.val ^ n.factorization p.val) • x) := by
          rw [← mul_smul, Nat.ordProj_mul_ordCompl_eq_self]
       _ = G.formalExp p d z := by rw [hx,G.pow_nsmul_formalExp]

lemma thicken [NeZero n] (hc : Thick p n c)
    (w y : G.pts (O p)) (e : n • G.reducePow p (depth p n c) w =
      G.reducePow p (depth p n c) y) :
    ∃ x, n • x = y ∧ G.reducePow p c x = G.reducePow p c w := by
  obtain ⟨z,nz,z0⟩ := thick_zero p G hc (y - n • w) (by rw [map_sub,map_nsmul,e,sub_self])
  exact ⟨z + w, by rw [smul_add,nz,sub_add_cancel], by rw [map_add,z0,zero_add]⟩

end

lemma lift_unit [NeZero n] {c} (hc : Thick p n c)
    (u : (O p)ˣ) (e : cut p (depth p n c) u = 1) :
    ∃ t : (O p)ˣ, t ^ n = u := by
  obtain ⟨t,r,-⟩ := thick_zero p (GS.Gm _) hc (Additive.ofMul u)
    (Additive.toMul.injective (Units.ext e))
  exact ⟨t.toMul, congrArg Additive.toMul r⟩

lemma lift_mod (G : GS (O p)) [G.IsSmooth] (hp : ¬ p.val ∣ n) (y : G.pts (O p))
    (w : G.pt (modP p)) (e : n • w = G.map (modP p) rfl y) :
    ∃ x, n • x = y ∧ G.map (modP p) rfl x = w := by
  let j := IsLocalRing.residue (O p)
  let f : LocalRes ℚ_[p] ≃+* ZMod p.val := PadicInt.residueField
  have r : f.toRingHom.comp j = modP p := PadicInt.toZMod_eq_residueField_comp_residue.symm
  have r' : f.symm.toRingHom.comp (modP p) = j := by rw [← r]; ext; simp
  obtain ⟨x,nx,h⟩ := (Congruence.residue_nsmul_lift G (p.val : O p) PadicInt.maximalIdeal_eq_span_p.symm
    (integral_unit p hp) y (G.map _ r' w)
    ((G.map_map_eq r' y).symm.trans
      ((congrArg (G.map _ r') e.symm).trans (map_nsmul ..)))).exists
  refine ⟨x,nx,?_⟩
  have ff : f.toRingHom.comp f.symm.toRingHom = RingHom.id _ := by ext; simp
  exact (G.map_map_eq (hi := rfl) (hj := r) (hij := rfl) r x).symm.trans
    ((congrArg (G.map _ r) h).trans
      ((G.map_map_eq (hi := r') (hj := r) (hij := rfl) ff w).trans (G.map_id w)))

lemma Mark.divide_mod (y : Mark V) (hp : ¬ p.val ∣ n)
    {b : ℤ →+* ZMod p.val} (w : (sm V).pt b) (h : n • w = y.over b) :
    ∃ x, n • x = y.pt (O p) ∧ (sm V).map (modP p) (Subsingleton.elim _ b) x = w := by
  let a := algebraMap ℤ (O p)
  obtain rfl := Subsingleton.elim b ((modP p).comp a)
  rw [← y.map (modP p) rfl] at h
  exact lift_mod p ((sm V).bc a) hp (y.over a) w h

/-- Odd construction: lift the fixed mark to an n-division point. -/
lemma Mark.fixed_div [NeZero n] (y : Mark V) {c} (hc : Thick p n c)
    (e : n • y.over (ink p (depth p n c)) = y.over (ink p (depth p n c))) :
    ∃ x, n • x = y.pt (O p) ∧ (sm V).map (cut p c) rfl x = y.over (ink p c) := by
  rw [← y.map (cut p c) rfl]
  rw [← y.map (cut p _) rfl] at e
  exact thicken p ((sm V).bc (algebraMap ℤ (O p))) hc (y.pt (O p)) (y.pt (O p)) e

lemma Mark.two_div (y : Mark V) {c} (hc : 0 < c) (hp : ¬ p.val ∣ 2)
    (e : 2 • y.over (ink p c) = 0) :
    ∃ x : (sm V).pts (O p), 2 • x = 0 ∧ (sm V).map (cut p c) rfl x = y.over (ink p c) :=
  tame p ((sm V).bc (algebraMap ℤ (O p))) hp hc 0 (y.over (ink p c)) (by rw [map_zero]; exact e)

lemma coprime_div {A : Type} [AddCommGroup A] (y : A) {m : ℕ} (hm : n.Coprime m)
    (h : ∃ x, n • x = m • y) : ∃ x, n • x = y := by
  obtain ⟨a,b,e⟩ := hm.isCoprime
  obtain ⟨x,hx⟩ := h
  use a • y + b • x
  rw [smul_add,smul_comm n,smul_comm n,hx,← natCast_zsmul y n,← natCast_zsmul y m,
      ← mul_smul,← mul_smul,← add_smul,e,one_smul]

/-- Even construction: divide a mark that's 3-torsion at depth. -/
lemma Mark.three_div [NeZero n] (y : Mark V) {c} (hc : Thick p n c)
    (h : n.Coprime 3) (e : 3 • y.over (ink p (depth p n c)) = 0) :
    ∃ x, n • x = y.pt (O p) := by
  let G := (sm V).bc (algebraMap ℤ (O p))
  let w : G.pts (O p) := y.pt (O p)
  rw [← y.map (cut p _) rfl] at e
  obtain ⟨x,hx,-⟩ := thick_zero p G hc (3 • w) (by rw [map_nsmul]; exact e)
  exact coprime_div w h ⟨x,hx⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact
