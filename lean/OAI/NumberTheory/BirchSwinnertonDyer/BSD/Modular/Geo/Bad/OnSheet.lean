module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Portrait.Transverse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Raw

/-!
# Local kernels on a sheet

See [Results](../Results.lean) for how these calculations apply to
Kummer classes at spherical, Iwahori and full level.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

open Sheet

instance (q : Nat.Primes) : Closed (center q) where
  surj := center_surj q
  complete := by
    rw [show RingHom.ker (center q) = IsLocalRing.maximalIdeal _ by
      ext s
      change center q s = 0 ↔ ¬ IsUnit s
      rw [unit_iff,not_not]]
    infer_instance

variable {q : Nat.Primes}

/-- Criterion for supersingular behavior on the sheet. -/
@[expose] def SS (A : GS (Sheet q)) : Prop :=
  Subsingleton ((A.tors q).pt (center q))

/-- Infinitesimal test of transverse deformation. -/
@[expose] def Obstruct (A : GS (Sheet q)) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S)
      (a : Sheet q →+* DualNumber S),
    a q.val = 0 ∧ a (w q)^2 = 0 ∧
      ¬ Function.Surjective ((A.tors q).map (DualNum.proj S) (f := a) rfl)

variable {A : GS (Sheet q)} {K : Type} [Field K]

/-- Torsion away from q continues rigidly to any local target. -/
lemma rigid (ha : A.AbDim 1) {n : ℕ} (hn : 0 < n) (he : ¬ q.val ∣ n)
    {S : Type} [CommRing S] [IsLocalRing S] (α : Sheet q →+* S) :
    Function.Bijective ((A.tors n).map α (f := .id _) (g := α) rfl) := by
  have := (ff_tors ha hn).1
  have hc : (n : kq q) ≠ 0 := mt (CharP.cast_eq_zero_iff _ _ _).mp he
  rw [← (Portrait.label_bijective_unit (A := A) (a := α) (center q) hc).of_comp_iff']
  simp only [Function.comp_def,label_map]
  exact Portrait.label_bijective_unit _ hc

namespace Sheet

def eig (q : Nat.Primes) : (ZMod q)ˣ →* (Sheet q)ˣ :=
  Units.map ((lift q).toMonoidHom.comp (ZMod.castHom dvd_rfl (kq q)).toMonoidHom)

lemma center_eig (u : (ZMod q)ˣ) : center q (eig q u) = ZMod.castHom dvd_rfl (kq q) u :=
  center_lift q _

lemma center_eig' (u : (ZMod q)ˣ) : center q (eig q u) = (u.val.val : kq q) := by
  rw [center_eig, ← map_natCast (ZMod.castHom dvd_rfl (kq q)), ZMod.natCast_zmod_val]

lemma eig_injective (q : Nat.Primes) : Function.Injective (eig q) :=
  Portrait.lift_injective _ _ center_eig'

lemma eig_pow (u : (ZMod q)ˣ) : (eig q u : Sheet q) ^ (q.val - 1) = 1 := by
  rw [← Units.val_pow_eq_pow_val, ← map_pow, ← Portrait.card_units, pow_card_eq_one',
    map_one, Units.val_one]

lemma pow_match (α : Sheet q →+* K) (x y : K) :
    x ^ (q.val-1) = y ^ (q.val-1) ↔
    ∃ u, α (eig q u) * x = y := by
  refine ⟨fun h => ?_, by rintro ⟨u, rfl⟩; rw [mul_pow,← map_pow,eig_pow,map_one,one_mul]⟩
  have hn := Portrait.step_pos q.val
  have : NeZero (q.val-1) := ⟨hn.ne'⟩
  by_cases hx : x = 0
  · rw [hx, zero_pow hn.ne'] at h
    exact ⟨1, by rw [hx,mul_zero]; exact (eq_zero_of_pow_eq_zero h.symm).symm⟩
  let f := α.toMonoidHom.comp ((Units.coeHom _).comp (eig q))
  have hi : Function.Injective f := by
    intro u v e
    by_contra hne
    have hd : IsUnit ((eig q u : Sheet q) - eig q v) := (unit_iff _ _).mpr (by
      rw [map_sub,center_eig,center_eig]
      exact sub_ne_zero.mpr ((ZMod.castHom _ _).injective.ne (mt Units.ext hne)))
    exact (hd.map α).ne_zero (by rw [map_sub]; exact sub_eq_zero.mpr e)
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  rw [Portrait.card_units] at hu
  obtain ⟨i, _, hxi⟩ := ((IsPrimitiveRoot.iff_orderOf.mpr hu).map_of_injective hi).eq_pow_of_pow_eq_one
    (ξ := y/x) (by rw [div_pow, ← h, div_self (pow_ne_zero _ hx)])
  exact ⟨u^i, show f (u^i) * x = y by rw [map_pow,hxi,div_mul_cancel₀ _ hx]⟩

lemma root_unit (v : (Sheet q)ˣ) : ∃ y : Sheet q, y^(q.val-1) = v := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (center q v) (Portrait.step_pos q.val)
  have hn : a ≠ 0 := by
    rintro rfl
    exact (v.isUnit.map (center q)).ne_zero (ha.symm.trans (zero_pow (Portrait.step_pos q.val).ne'))
  obtain ⟨y,_,hy⟩ := root_lift _ (center_surj q) _ hn (by
    rw [Nat.cast_sub q.2.one_lt.le, CharP.cast_eq_zero]
    simp) ha
  exact ⟨_,hy⟩

lemma fixes_root (α : Sheet q →+* K) (i : ℂ →+* K)
    (g : K →+* K) (ha : g.comp α = α) (hi : g.comp i = i)
    (v : (Sheet q)ˣ) {x : K} (hx : x^(q.val-1) + α (q.val * (v:Sheet q)) = 0) :
    g x = x := by
  obtain ⟨y, hy⟩ := root_unit v
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-(q.val : ℂ)) (Portrait.step_pos q.val)
  obtain ⟨u, rfl⟩ := (pow_match α (i c * α y) x).mp (by
    rw [mul_pow, ← map_pow, ← map_pow, hc, hy, eq_neg_of_add_eq_zero_left hx,
      map_mul,map_natCast,map_neg,map_natCast,neg_mul])
  rw [map_mul,map_mul]
  simp only [← RingHom.comp_apply,ha,hi]

end Sheet

/-- Readout in the supersingular case: one coordinate, with
(q-1)-power detecting the line. -/
structure High (G : GS (Sheet q)) where
  d : LineForm q
  z : ∀ {K : Type} [Field K] (α : Sheet q →+* K), G.pt α → K
  injective : ∀ {K : Type} [Field K] (α : Sheet q →+* K), Function.Injective (z α)
  zero : ∀ {K : Type} [Field K] (α : Sheet q →+* K), z α 0 = 0
  line : ∀ {K : Type} [Field K] (α : Sheet q →+* K) (x y : G.pt α),
    z α x ^ (q.val-1) = z α y ^ (q.val-1) ↔ ∃ a : (ZMod q)ˣ, a.val.val • x = y
  root : ∀ {K : Type} [Field K] (α : Sheet q →+* K) (x : G.pt α), x ≠ 0 →
    d.f.eval₂ α ((z α x)^(q.val-1)) = 0
  map : ∀ {K W : Type} [Field K] [Field W] {α : Sheet q →+* K} {β : Sheet q →+* W}
    (i : K →+* W) (hi : i.comp α = β) (x : G.pt α),
    z β (G.map i hi x) = i (z α x)
  integral : ∀ {K O : Type} [Field K] (α : Sheet q →+* K) [CommRing O] [IsLocalRing O]
    (i : O →+* K), Function.Injective i → ∀ β : Sheet q →+* O, i.comp β = α →
    ∀ x y, (∃ a, i a = z α x) → (∃ b, i b = z α y) →
    ∃ e, z α (x+y) = z α x + z α y + z α x * z α y * i e

namespace Portrait
open Polynomial

variable {G : GS (Sheet q)} [G.FiniteFree] (p : Portrait (center q) G)

lemma line_root (hl : p.F 0 = (p.line q).comp (X^(q.val-1)) * X)
    (α : Sheet q →+* K) {x : G.pt α} (hx : x ≠ 0) (h : label (center q) G x = 0) :
    (p.line q).eval₂ α ((p.coord x)^(q.val-1)) = 0 := by
  have hn : p.coord x ≠ 0 := fun he => hx (p.ext (by rw [h,map_zero]) (by rw [he,p.coord_zero]))
  have := p.root x
  rwa [h,hl,eval₂_mul,eval₂_X,mul_eq_zero_iff_right hn,eval₂_comp,eval₂_pow,eval₂_X] at this

private lemma integral (α : Sheet q →+* K)
    {O : Type} [CommRing O] [IsLocalRing O]
    (i : O →+* K) (hi : Function.Injective i)
    (β : Sheet q →+* O) (hb : i.comp β = α)
    (x y : G.pt α) (hx : label (center q) G x = 0) (hy : label (center q) G y = 0)
    (hx' : ∃ a, i a = p.coord x) (hy' : ∃ b, i b = p.coord y) :
    ∃ e, p.coord (x+y) = p.coord x + p.coord y + p.coord x * p.coord y * i e := by
  have aux (t : G.pt α) (ht : ∃ a, i a = p.coord t) : ∃ u, G.map i hb u = t := by
    obtain ⟨a, ha⟩ := ht
    obtain ⟨u, hu, he⟩ := p.point (label (center q) G t) (a := β) (u := a)
      (hi (by rw [hom_eval₂,hb,ha,p.root,map_zero]))
    exact ⟨u, p.ext (by rw [label_map,hu]) (by rw [p.coord_map,he,ha])⟩
  obtain ⟨x,rfl⟩ := aux x hx'
  obtain ⟨y,rfl⟩ := aux y hy'
  rw [label_map] at hx hy
  obtain ⟨e,he⟩ := p.coord_add hx hy
  refine ⟨e, ?_⟩
  rw [← map_add,coord_map,coord_map,coord_map, ← map_mul, ← map_mul, ← map_add, ← he, ← map_add]
  congr 1
  abel

lemma transverse [(A.tors q).FiniteFree] (p : Portrait (center q) (A.tors q))
    (ha : A.AbDim 1) (h : Obstruct A) : p.Transverse q (w q) :=
  ⟨p.associated_tors ha, params q, h⟩

end Portrait

lemma high (ha : A.AbDim 1) (h : Obstruct A) (ss : SS A) : Nonempty (High (A.tors q)) := by
  have := (ff_tors ha q.2.pos).1
  have : Subsingleton ((A.tors q).pt (center q)) := ss
  obtain ⟨p,he⟩ := Portrait.exists_eigen (center q) ha (eig q) center_eig'
  obtain ⟨hd,hc⟩ := (p.d_cases ha).resolve_left (by simp [Nat.card_unique,q.2.one_lt.ne])
  have hd' := hd.trans (Portrait.Transverse.ss_arith q)
  have hl := he.line_eq (eig_injective q) hd'
  obtain ⟨b,B,hf,hb,hB⟩ := (p.transverse ha h).ss_line hl hd hc
  obtain ⟨hd,hm⟩ := p.line_degree hd'
  have hi {K : Type} [Field K] (α : Sheet q →+* K) :
      Function.Injective (p.coord (a := α)) :=
    fun _ _ => p.ext (Subsingleton.elim ..)
  refine ⟨{
    d := ⟨_,hm,hd,b,B,hf,hb,hB⟩
    z := fun _ => p.coord
    injective := hi
    zero := fun _ => p.coord_zero
    line := ?_
    root := fun α _ hx => p.line_root hl α hx (Subsingleton.elim ..)
    map := fun i h => p.coord_map i h
    integral := fun α _ _ i hi β hb x y =>
      p.integral α i hi β hb x y (Subsingleton.elim ..) (Subsingleton.elim ..)
  }⟩
  intro K _ α x y
  rw [pow_match α]
  exact exists_congr fun u => by rw [← he.coord u (Subsingleton.elim ..), (hi α).eq_iff]

namespace Low

/-- Fixed line iff fixed point, for ordinary inertia. -/
private lemma fixes_line [(A.tors q).FiniteFree] (α : Sheet q →+* K)
    (g : K →+* K) (hg : g.comp α = α)
    (hz : ∀ t : (A.tors q).pt α, label (center q) (A.tors q) t = 0 →
      (A.tors q).map g hg t = t)
    (x : (A.tors q).pt α) :
    (∃ a : (ZMod q)ˣ, a.val.val • (A.tors q).map g hg x = x) ↔
      (A.tors q).map g hg x = x := by
  refine ⟨?_, fun h => ⟨1,by simp [h,ZMod.val_one]⟩⟩
  rintro ⟨a, ha⟩
  by_cases hx : label (center q) (A.tors q) x = 0
  · exact hz x hx
  have hs := congrArg (label (center q) (A.tors q)) ha
  rw [map_nsmul,label_map] at hs
  let : Module (ZMod q) ((A.tors q).pt (center q)) :=
    AddCommGroup.zmodModule (fun y : (A.tors q).pt (center q) => GS.tors_nsmul y)
  rw [← Nat.cast_smul_eq_nsmul (ZMod q), ZMod.natCast_zmod_val] at hs
  have this : a.val = 1 := by
    by_contra hne
    apply hx
    rw [← inv_smul_smul₀ (sub_ne_zero.mpr hne) (label (center q) _ x),
      sub_smul,hs,one_smul,sub_self,smul_zero]
  simpa [this,ZMod.val_one] using ha

end Low

open Polynomial in
/-- Ordinary readout. One key (possibly zero) controls fixation of
any given family. Line fixation is equivalent to point fixation. -/
lemma low (ha : A.AbDim 1) (h : Obstruct A) (ho : ¬ SS A)
    (α : Sheet q →+* K) (i : ℂ →+* K)
    {J : Type} (x : J → (A.tors q).pt α) :
    ∃ z : K, (z = 0 ∨ ∃ d : OrdForm q, d.f.eval₂ α z = 0) ∧
      ∀ (g : K →+* K) (hg : g.comp α = α), g.comp i = i →
        ((∀ j, (A.tors q).map g hg (x j) = x j) ↔ g z = z) ∧
        ∀ t, (∃ a : (ZMod q)ˣ, a.val.val • (A.tors q).map g hg t = t) ↔
          (A.tors q).map g hg t = t := by
  have := (ff_tors ha q.2.pos).1
  obtain ⟨p,he⟩ := Portrait.exists_eigen (center q) ha (eig q) center_eig'
  obtain ⟨hd,hc⟩ := (p.d_cases ha).resolve_right
    (fun h' => ho (Nat.card_eq_one_iff_unique.mp h'.2).1)
  have hl := he.line_eq (eig_injective q) (D := 1)
    (by rw [hd,one_mul,Nat.sub_add_cancel q.2.one_lt.le])
  have ht := p.transverse ha h
  obtain ⟨u,hu⟩ := ht.ordinary_line hd
  have hz (g : K →+* K) (hg : g.comp α = α) (hi : g.comp i = i)
      (t : (A.tors q).pt α) (ht0 : label (center q) (A.tors q) t = 0) :
      (A.tors q).map g hg t = t := by
    by_cases hn : t = 0
    · rw [hn,map_zero]
    apply p.ext (label_map ..)
    rw [p.coord_map]
    apply fixes_root α i g hg hi u
    have := p.line_root hl α hn ht0
    rwa [hu,eval₂_add,eval₂_X,eval₂_C] at this
  by_cases hz' : ∀ j, label (center q) (A.tors q) (x j) = 0
  · exact ⟨0,.inl rfl,fun g hg hi =>
      ⟨iff_of_true (fun j => hz g hg hi _ (hz' j)) (map_zero g),
       Low.fixes_line α g hg (hz g hg hi)⟩⟩
  obtain ⟨j,hj⟩ := not_forall.mp hz'
  obtain ⟨b,B,hf,hb⟩ := ht.ordinary_branch hl hd hc hj
  refine ⟨p.coord (x j),.inr ⟨⟨_,p.monic _, (p.natDegree _).trans hd,b,B,hf,hb⟩,p.root _⟩,
    fun g hg hi => ⟨?_,Low.fixes_line α g hg (hz g hg hi)⟩⟩
  rw [← p.coord_map _ hg]
  refine ⟨fun h' => by rw [h'], fun he' k => ?_⟩
  obtain ⟨m,hm⟩ := mem_zmultiples_of_prime_card hc hj (g' := label (center q) _ (x k))
  have h' := hz g hg hi (x k - m • x j) (by rw [map_sub,map_zsmul,sub_eq_zero]; exact hm.symm)
  rwa [map_sub,map_zsmul,p.ext (label_map ..) he',sub_left_inj] at h'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
