module

import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Site.Location
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Orbital
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Wind
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicSupport
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Linear
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.Tone

/-! Building a moment-method certificate for representations realized by
lisse adic systems. The point cycle gives a map intertwining simultaneously
at all marked Frobenii; lifting all endomorphisms gives the twisted identity. -/

set_option autoImplicit false

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space Site Module Function

variable {s : Disk} {ℓ : ℕ} [Fact ℓ.Prime] {D : Spc}

public structure Appointment (j : D ⟶ s.line) {p : etale.Pt D}
    (X : FRep ℚ_[ℓ] (Loop p)) where
  A : Adic ℓ etale s.line
  support : A.Supported j
  l : (A.pull j).Lisse
  sound : (A.pt (p.map j)).Sound
  e : X ≃ₗ[ℚ_[ℓ]] (A.pt (p.map j)).Q
  respects (g) (x) : e (X.ρ g x) = l.rep p g (e x)
  fg (i) : ((A.image s.proj i).pt (geoPt s.x)).FG
  zero : Subsingleton ((A.image s.proj 0).pt (geoPt s.x)).Q
  hi : (A.image s.proj 2).Lisse
  trace (f : A.Hom A) (n : ℕ+) :
    (s.x_fixed.mul n).clock.Equation s.proj A f
  inv : InvertibleOn s.line ℓ
  c : PointCycle s.proj inv
  w : ((Wind inv).pt (p.map j)).Q
  onto : Surjective (((Wind.gust A c).pt (p.map j)).Q w)

namespace Appointment
variable {j : D ⟶ s.line} {p : etale.Pt D} {X : FRep ℚ_[ℓ] (Loop p)}
  (ap : Appointment j X)

private abbrev M := ap.A.Hom ap.A

private def trunk (f : ap.M) : X.Hom X :=
  ⟨ap.e.symm.conj (f.pt (p.map j)).Q, fun g => by
    ext x
    change ap.e.symm ((f.pt _).Q (ap.e (X.ρ g x))) =
      X.ρ g (ap.e.symm ((f.pt _).Q (ap.e x)))
    apply ap.e.injective
    rw [ap.respects, ap.respects, ap.e.apply_symm_apply, ap.e.apply_symm_apply]
    exact (ap.l.natural_Q ap.l g (f.pull j) _).symm⟩

private lemma trunk_val (f : ap.M) (x) :
    ap.e (ap.trunk f x) = (f.pt (p.map j)).Q (ap.e x) :=
  ap.e.apply_symm_apply _

private lemma trunk_id :
    ap.trunk ap.A.id = Representation.IntertwiningMap.id _ := by
  ext x
  exact ap.e.injective ((ap.trunk_val _ _).trans
    (LinearMap.congr_fun Tower.id_Q _))

private lemma trunk_comp (f g : ap.M) :
    ap.trunk (f.comp g) = (ap.trunk f).comp (ap.trunk g) := by
  ext x
  change ap.trunk _ x = ap.trunk f (ap.trunk g x)
  apply ap.e.injective
  rw [ap.trunk_val, ap.trunk_val, ap.trunk_val]
  exact LinearMap.congr_fun ((f.pt _).comp_Q (g.pt _)) _

private def trunkMap : ap.M →+ X.Hom X :=
  AddMonoidHom.mk' ap.trunk fun f g => by
    ext x
    change ap.trunk (f+g) x = ap.trunk f x + ap.trunk g x
    apply ap.e.injective
    rw [map_add, ap.trunk_val, ap.trunk_val, ap.trunk_val]
    exact LinearMap.congr_fun ((f.pt (p.map j)).add_Q (g.pt _)) _

private lemma trunk_smul (a : ℤ_[ℓ]) (f : ap.M) :
    ap.trunkMap (a • f) = algebraMap ℤ_[ℓ] ℚ_[ℓ] a • ap.trunkMap f := by
  ext x
  change ap.trunk (a • f) x = algebraMap ℤ_[ℓ] ℚ_[ℓ] a • ap.trunk f x
  apply ap.e.injective
  rw [map_smul, ap.trunk_val, ap.trunk_val, Adic.Hom.smul_Q]
  rfl

variable (path : etale.PathBase D) (emb : etale.Embedded j)

include path in
private lemma trunk_inj : Injective ap.trunkMap := by
  intro f g e
  apply ap.support.ext
  apply ap.l.faithful_Q ap.l path ap.sound ap.sound
  change (f.pt _).Q = (g.pt _).Q
  ext x
  obtain ⟨x,rfl⟩ := ap.e.surjective x
  change ap.trunk f = ap.trunk g at e
  rw [← ap.trunk_val, ← ap.trunk_val, e]

include path emb in
private lemma reaches (i : X.Hom X) :
    ∃ k : ℕ, ∃ f : ap.M, ap.trunk f = (ℓ^k : ℕ) • i := by
  let u := ap.e.conj i.toLinearMap
  have hu (x) : u (ap.e x) = ap.e (i x) :=
    congrArg (fun y => ap.e (i y)) (ap.e.symm_apply_apply x)
  have e (a : Loop p) (x) : (ap.l.rep p a) (u x) = u (ap.l.rep p a x) := by
    obtain ⟨x,rfl⟩ := ap.e.surjective x
    erw [hu, ← ap.respects, ← ap.respects, hu]
    exact congrArg _ (LinearMap.congr_fun (i.isIntertwining' a) x).symm
  obtain ⟨k,g,hg⟩ := ap.l.full_Q ap.l path ap.sound ap.sound.fg u e
  obtain ⟨f,rfl⟩ := emb.full_adic ap.support ap.support g
  refine ⟨k,f,?_⟩
  change (f.pt (p.map j)).Q = _ at hg
  ext x
  change ap.trunk f x = (ℓ^k : ℕ) • i x
  apply ap.e.injective
  erw [ap.trunk_val, hg, map_nsmul, LinearMap.smul_apply, hu]

include path emb in
private lemma anchored (i : X.Hom X) :
    ∃ a : ℚ_[ℓ], ∃ f, i = a • ap.trunk f := by
  obtain ⟨k,f,hf⟩ := ap.reaches path emb i
  refine ⟨((↑(ℓ^k : ℕ)) : ℚ_[ℓ])⁻¹,f,?_⟩
  rw [hf, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ]]
  exact (inv_smul_smul₀ (by exact_mod_cast pow_ne_zero k (NeZero.ne ℓ)) _).symm

private abbrev Hi (i) := ap.A.image s.proj i
private abbrev T (i) := (ap.Hi i).pt (geoPt s.x)
private abbrev Fro (i) : End ℚ_[ℓ] (ap.T i).Q := ((ap.Hi i).gf s.x_fixed).Q

private abbrev top (i : ℕ) (f : ap.M) : (ap.T i).Hom (ap.T i) :=
  (f.image s.proj i).pt _

include path emb in
private lemma bloom (i : ℕ) :
    ∃ a : X.Hom X →ₗ[ℚ_[ℓ]] End ℚ_[ℓ] (ap.T i).Q,
      ∀ f : ap.M, a (ap.trunk f) = (ap.top i f).Q := by
  let t := AddMonoidHom.mk' (ap.top i) (by
    intro f g; unfold top; rw [Adic.Hom.add_image]; rfl)
  exact Tower.extend_op ap.trunkMap ap.trunk_smul (ap.trunk_inj path)
    (ap.reaches path emb) t

private lemma top_comp (f g : ap.M) (i) :
    (ap.top i (f.comp g)).Q = (ap.top i f).Q.comp (ap.top i g).Q := by
  unfold top
  rw [Adic.Hom.comp_image]
  exact (ap.top i f).comp_Q (ap.top i g)

private lemma top_comm (f : ap.M) (i) : Commute (ap.Fro i) (ap.top i f).Q := by
  have h := congrArg Tower.Hom.Q ((f.image s.proj i).pass s.x_fixed.step)
  rw [Tower.Hom.comp_Q, Tower.Hom.comp_Q] at h
  exact h

private def decoration (i : ℕ) : Scene.Decorated X where
  M := (ap.T i).Q
  finite := (ap.fg i).Q
  F := ap.Fro i
  act := (ap.bloom path emb i).choose
  act_id := by
    rw [← ap.trunk_id, (ap.bloom path emb i).choose_spec]
    unfold top
    rw [Adic.id_image]
    exact (Tower.id_Q (T := ap.T i))
  act_comp a b := by
    obtain ⟨u,f,rfl⟩ := ap.anchored path emb a
    obtain ⟨v,g,rfl⟩ := ap.anchored path emb b
    have e : (u • ap.trunk f).comp (v • ap.trunk g) =
        u • v • ap.trunk (f.comp g) := by
      rw [ap.trunk_comp]
      ext x
      change u • ap.trunk f (v • ap.trunk g x) = _
      rw [map_smul]
      rfl
    rw [e, map_smul, map_smul, map_smul, map_smul]
    simp only [(ap.bloom path emb i).choose_spec, ap.top_comp,
      smul_mul_assoc, mul_smul_comm]
    rw [smul_comm]
    rfl
  comm a := by
    obtain ⟨u,f,rfl⟩ := ap.anchored path emb a
    rw [map_smul, (ap.bloom path emb i).choose_spec]
    exact (ap.top_comm f i).smul_right _

private lemma decorated (i : ℕ) (f : ap.M) :
    (ap.decoration path emb i).act (ap.trunk f) = (ap.top i f).Q :=
  (ap.bloom path emb i).choose_spec f

variable (b : Journey (p.map (j ≫ s.proj)) (geoPt s.x))

private abbrev wPair := Wind.gust ap.A ap.c

private abbrev wp := ap.wPair.pt (p.map j)

private def π : X →ₗ[ℚ_[ℓ]] (ap.T 2).Q :=
  (ap.hi.via b).Q.comp ((ap.wp.Q ap.w).comp ap.e.toLinearMap)

private lemma π_onto : Surjective (ap.π b) :=
  (ap.hi.via_bijective b).Q.2.comp (ap.onto.comp ap.e.surjective)

private lemma qid {R T U : Tower ℓ} (p : R.Pair T U) (f : T.Hom T) (g : U.Hom U)
    (h : p.Comm p R.id f g) (w x) : g.Q (p.Q w x) = p.Q w (f.Q x) := by
  simpa only [Tower.id_Q, LinearMap.id_apply] using h.Q w x

private lemma π_nat0 (f : ap.M) (x : X) :
    (ap.top 2 f).Q (ap.π b x) = ap.π b (ap.trunk f x) := by
  let g := f.image s.proj 2
  change (g.pt _).Q ((ap.hi.via b).Q (ap.wp.Q ap.w (ap.e x))) =
    (ap.hi.via b).Q (ap.wp.Q ap.w (ap.e (ap.trunk f x)))
  erw [← ap.hi.natural_Q ap.hi b g, ap.trunk_val]
  exact congrArg (ap.hi.via b).Q (qid ap.wp (f.pt _) (g.pt (p.map (j ≫ s.proj)))
    ((Wind.gust_natural ap.A ap.c f).pt (p.map j)) ap.w (ap.e x))

private lemma π_nat (i : X.Hom X) (x : X) :
    (ap.decoration path emb 2).act i (ap.π b x) = ap.π b (i x) := by
  obtain ⟨a,f,rfl⟩ := ap.anchored path emb i
  rw [map_smul, decorated]

  change a • (ap.top 2 f).Q (ap.π b x) = ap.π b (a • ap.trunk f x)
  rw [ap.π_nat0, map_smul]

private lemma wind_lisse : ((Wind ap.inv).pull j).Lisse :=
  fun n => (Wind.lisse ap.inv n).pull j

variable (o : Orbit s j p)

private lemma gust_loop (g : Loop p) (x : X) :
    (ap.hi.via (g.push (j ≫ s.proj))).Q (ap.wp.Q ap.w (ap.e x)) =
      ap.wp.Q (ap.wind_lisse.rep p g ap.w) (ap.e (X.ρ g x)) := by
  rw [ap.respects]
  exact (ap.wind_lisse.pair ap.l (ap.hi.pull (j ≫ s.proj)) g (ap.wPair.pull j)).Q _ _

private lemma marked_fro (m : o.scene.Mark) (x : X) :
    (ap.Fro 2 ^ m.n) (ap.π b x) =
      ((s.p : ℚ_[ℓ])^s.d)^m.n • ap.π b (X.ρ m.g x) := by
  obtain ⟨y,a,hy,e,k⟩ := o.marked m
  have scalar : ap.wind_lisse.rep p m.g ap.w =
      ((s.p : ℚ_[ℓ])^s.d)^m.n • ap.w := by
    apply (ap.wind_lisse.via_bijective a).Q.1
    erw [map_smul, k, via_there, Adic.pull_gf, Wind.gf,
      ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], Nat.cast_pow, pow_mul]
    rfl
  have relay := s.relay m.n hy e a b

  rw [← k] at relay
  have h := via_square ap.hi b relay (ap.wp.Q ap.w (ap.e x))
  have pow : (ap.hi.via (s.x_fixed.step.journey ^ m.n)).Q = ap.Fro 2 ^ m.n := by
    change ap.hi.rep _ (_ ^ _) = _
    rw [map_pow, Adic.Lisse.rep_apply, via_frob]
  rw [pow, gust_loop, scalar, map_smul, LinearMap.smul_apply] at h
  exact h.symm.trans ((ap.hi.via b).Q.map_smul _ _)

set_option backward.isDefEq.respectTransparency.types false in
private lemma letter_tone (n : ℕ+) (f : ap.M) (u : s.E n) (hu : u ∈ Orbit.points j n) :
    LinearMap.trace ℚ_[ℓ] X ((ap.trunk f).toLinearMap * X.ρ (o.letter u)) =
      tone f (s.z_fixed u) := by
  have h := (Orbit.mem u).mp hu
  let a := o.path u h
  let e := ap.e.trans (LinearEquiv.ofBijective _ (ap.l.via_bijective a).Q)
  rw [← tone_pull f _ (o.fixed u h) j (o.fac ..)]
  unfold tone
  rw [← LinearMap.trace_conj' _ e]
  congr 1
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := e.surjective x
  change e (ap.trunk f (X.ρ _ (e.symm (e x)))) = _
  rw [e.symm_apply_apply]
  change (ap.l.via a).Q (ap.e (ap.trunk f (X.ρ (o.letter u) x))) = _
  rw [ap.trunk_val, ap.respects, o.letter_eq u h]
  calc
    _ = ((f.pull j).pt _).Q ((ap.l.via a).Q _) := ap.l.natural_Q ap.l a (f.pull j) _
    _ = _ := by rw [via_there]; rfl

private lemma tone_off (f : ap.M) {n} {x : spec s.Ω ⟶ s.line} (hx : GFFixed s.p n x)
    (h : spot x ∉ Set.range (ptMap j)) :
    tone f hx = 0 := by
  have k : ¬(geoPt x).Hit j := by
    rintro ⟨t,ht⟩
    apply h
    refine ⟨t.loc, ?_⟩
    rw [← Pt.loc_map, ht]
    exact ((geoPt x).loc_eq (spot (𝟙 (spec s.Ω)))).trans (spot_eq ..).symm
  have : ∀ i, Subsingleton ((ap.A.pt (geoPt x)).obj i) :=
    fun i => ap.support i _ k
  have : Subsingleton (ap.A.pt (geoPt x)).Q :=
    Tower.Q_zero_iff.mpr fun t => by
      rw [show t = 0 from Tower.lim.ext' fun _ => Subsingleton.elim _ _, map_zero]
  unfold tone
  exact (congrArg _ (Subsingleton.elim _ _)).trans (map_zero _)

private lemma match_twist (i : ℕ) (n : ℕ+) (f : ap.M) :
    (ap.decoration path emb i).twist (ap.trunk f) n =
      tone (f.image s.proj i) (s.x_fixed.mul n) := by
  unfold tone Scene.Decorated.twist
  rw [ap.decorated, Adic.gf_pow _ s.x_fixed]
  rfl

private lemma sum_trace [LynFacts] (n : ℕ+) (f : ap.M)
    (h : spot s.infy ∉ Set.range (ptMap j)) :
    ((o.scene.obs n).map (fun g => LinearMap.trace ℚ_[ℓ] X
      ((ap.trunk f).toLinearMap * X.ρ g))).sum =
        (ap.decoration path emb 2).twist (ap.trunk f) n -
          (ap.decoration path emb 1).twist (ap.trunk f) n := by
  have z : tone (f.image s.proj 0) (s.x_fixed.mul n) = 0 := by
    have := ap.zero
    unfold tone
    exact (congrArg _ (Subsingleton.elim _ _)).trans (map_zero _)
  have t := refrain (s.x_fixed.mul n) f (ap.trace f n)
  rw [z, zero_sub, add_comm, ← sub_eq_add_neg, ap.tone_off f ((s.x_fixed.mul n).comp _) h, zero_add] at t
  rw [ap.match_twist, ap.match_twist, t, Orbit.observations, Multiset.map_map]
  calc
    _ = ∑ u ∈ Orbit.points j n, tone f (s.z_fixed u) :=
      Finset.sum_congr rfl (fun u hu => ap.letter_tone o n f u hu)
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun u _ hu =>
      ap.tone_off _ _ (fun hh => hu ((Orbit.mem _).mpr hh)))

private lemma twist_smul (D : Scene.Decorated X) (i : X.Hom X) (a : ℚ_[ℓ]) (n) :
    D.twist (a • i) n = a * D.twist i n := by
  rw [Scene.Decorated.twist, map_smul, smul_mul_assoc, map_smul]; rfl

include ap path emb b in
public lemma certificate [LynFacts] (h : spot s.infy ∉ Set.range (ptMap j)) :
    Nonempty (Scene.Certificate.{_,1} o.scene ((s.p : ℚ_[ℓ]) ^ s.d) X) := by
  refine ⟨ap.decoration path emb 1, ap.decoration path emb 2, ap.π b,
    ap.π_onto b, ap.marked_fro b o, ap.π_nat path emb b, ?_⟩
  intro n hn i
  obtain ⟨a,f,rfl⟩ := ap.anchored path emb i
  rw [twist_smul, twist_smul, ← mul_sub]
  have e := ap.sum_trace path emb o ⟨n,hn⟩ f h
  convert congrArg (a * ·) e using 1
  simp [← Multiset.sum_map_mul_left]
  rfl

end Appointment
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
