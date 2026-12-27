module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Diagonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Local


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact

open BSD.Common Cubic _root_.CategoryTheory CategoryTheory AlgebraicGeometry

variable {V : WeierstrassCurve ℤ} {S T K : Type}
variable [CommRing S] [CommRing T] [Field K]
variable {E : EC ℚ} {P : Biext E.toGS E.toGS}
variable {n : ℕ}

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact.Flag

variable [NeZero n] {p q : Nat.Primes} {v : Place ℚ}
variable (B : Book V E P) (W : Wheel E.toAV n)

abbrev finite (p : Nat.Primes) := Place.finite (ratPlace p)
abbrev infinity := Place.infinite ratInf

namespace Book

abbrev Soluble (y : Mark V) := W.absolute.IsLocal (B.pt y)

abbrev SolubleAt (y : Mark V) (v : Place ℚ) :=
  ∃ t, W.aug.onPts v.Completion t = E.extend ℚ _ (B.pt y)

def window (y z : Mark V) : W.Window P (B.pt y) (B.pt z) (B.h y z) :=
  Classical.choice (W.window_nonempty P _ (B.fst y z) (B.snd y z))

def fee (y z : Mark V) := (B.window W y z).cost

variable {y z : Mark V}

lemma fee_support (hy : B.Soluble W y) (hz : B.Soluble W z) :
    (Function.support (B.fee W y z)).Finite :=
  (B.window W y z).cost_support hy hz

lemma fee_sum (hy : B.Soluble W y) (hz : B.Soluble W z) :
    ∑ᶠ v, B.fee W y z v = W.contact P (B.pt y) (B.pt z) :=
  (B.window W y z).cost_sum hy hz

lemma mixed_sum (hy : B.Soluble W y) (hz : B.Soluble W z) :
    ∑ᶠ v, (B.fee W y z v - B.fee W y y v) = W.contact P (B.pt y) (B.pt z - B.pt y) := by
  rw [finsum_sub_distrib (B.fee_support W hy hz) (B.fee_support W hy hy),
    B.fee_sum W hy hz, B.fee_sum W hy hy,sub_eq_iff_eq_add,
    ← W.contact_add_right P hy (hz.sub hy) hy, sub_add_cancel]

lemma soluble_split (h : W.Split v) : B.SolubleAt W y v :=
  W.absolute.tr_split h _

lemma fee_split (hy : B.Soluble W y) (hz : B.Soluble W z) (h : W.Split v) :
    B.fee W y z v = 0 :=
  (B.window W y z).cost_split hy hz h

section

variable {B}

def spine (L : B.Reading ((inc p).comp (algebraMap ℤ (O p)))) :
    GroupModel (O p) (E.toGS.bc (algebraMap ℚ ℚ_[p])) :=
  ⟨(sm V).bc (algebraMap ℤ (O p)), L.i.hom⟩

lemma good (L : B.Reading ((inc p).comp (algebraMap ℤ (O p)))) :
    W.GoodFor p (spine L) := by
  constructor
  · change ((sm V).bc _).IsSmooth
    infer_instance
  · change ((sm V).bc _).FiniteType
    infer_instance
  · left
    change (((sm V).bc _).bc _).GeomConnected
    infer_instance

end

lemma soluble_unram (h : W.Unram p) : B.SolubleAt W y (finite p) := by
  obtain ⟨L⟩ := B.read ((inc p).comp (algebraMap ℤ (O p)))
  obtain ⟨x,hx⟩ := W.aug_unram h _ (good W L) (y.pt (O p))
  refine ⟨x,hx.trans ?_⟩
  exact (congrArg (L.i.hom.onPts ℚ_[p]) (y.map (inc p) (a := algebraMap ℤ _) rfl)).trans (L.point y)

lemma fee_unram (hy : B.Soluble W y) (hz : B.Soluble W z) (h : W.Unram p)
    (c : y.OnChart z (algebraMap ℤ (O p))) :
    B.fee W y z (finite p) = 0 := by
  let a := algebraMap ℤ (O p)
  obtain ⟨L⟩ := B.read ((inc p).comp a)
  apply (B.window W y z).cost_unram hy hz (B.fst y z) (B.snd y z) h
    _ (good W L) (B.Q.bc a) L.r (B.front y z a)
  exact (congrArg (L.r.app (algebraMap ℚ_[p] ℚ_[p]))
    (B.map_front c (inc p) rfl)).trans (L.frame y z)

lemma soluble_div (v : Place ℚ) (i : S →+* v.Completion)
    (h : ∃ x, n • x = y.pt S) : B.SolubleAt W y v := by
  obtain ⟨_,hx⟩ := h
  obtain ⟨t,ht⟩ := B.over_divisible i hx
  exact ⟨W.diag.onPts _ t,(congrArg (fun f => f.onPts _ t) W.diag_aug).trans ht⟩

/-- Cyclic formula using the entry, for each point on the trace fiber
over any extension field K (encoded by its corresponding origin t). -/
theorem evaluation [Algebra ℚ K] (z : Mark V)
    (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (t) (h : W.IsOrigin j (B.pt y) t) :
    ∃ a : Kˣ,
      algebraMap K (AlgebraicClosure K) a =
        (B.entry (fun i => W.coord j i (W.originX j (B.pt y) t)) y z : AlgebraicClosure K) ∧
      (B.window W y z).bridge.Gauge j t (W.weight.restrict j).val a := by
  let x (i) := W.coord j i (W.originX j (B.pt y) t)
  have e : ∑ i, x i = E.extend ℚ _ (B.pt y) := by
    unfold x; rw [← W.aug_onPts, W.aug_originX]
  have act (σ : GalAbs K) (i) :
      (P.over K).act σ (B.frame (x i) z) = B.frame (x (i + W.χj j σ)) z := by
    have m := W.coord_res j σ i (W.originX j (B.pt y) t)
    rw [(W.isOrigin_iff ..).mp h σ] at m
    exact (B.map_frame (σ.restrictScalars ℚ).toAlgHom (x i) z).trans
      (congrArg (fun w => B.frame w z) m.symm)
  obtain ⟨a,s,g⟩ := (B.window W y z).gauge j t h (fun i => B.frame (x i) z)
    (fun _ => B.frame_fst ..) (fun _ => B.frame_snd ..) act
  let L := (P.over K).geom
  exact ⟨a, congrArg Units.val ((L.eq_ratio _ s.symm).trans
    (L.eq_ratio _ (B.entry_sum e z).symm).symm), g⟩

lemma fee_diag (hy : B.Soluble W y) (hz : B.Soluble W z)
    (v : Place ℚ) {a : v.Completionˣ} (h : B.Diagonal n y z a) :
    B.fee W y z v = W.symbol v a := by
  obtain ⟨x, nx, r, eqn⟩ := h
  have hx : W.aug.onPts _ (W.diag.onPts _ x) = E.extend ℚ _ (B.pt y) :=
    (congrArg (fun f => f.onPts _ x) W.diag_aug).trans nx
  obtain ⟨t,ht,orig⟩ := W.exists_origin v.prolong _ hx
  obtain ⟨b,s,g⟩ := B.evaluation W z v.prolong t ht
  have q (i) : W.coord v.prolong i (W.originX v.prolong (B.pt y) t) =
      E.extend v.Completion _ x := by
    rw [orig]; exact W.tuple_diag ..
  simp_rw [q] at s
  have bval : b = B.entry (fun _ : ZMod n => x) y z := by
    apply Units.ext
    apply (algebraMap v.Completion (AlgebraicClosure v.Completion)).injective
    exact s.trans (B.map_entry (Scroll.sum_repeat nx) z (IsScalarTower.toAlgHom ..)).symm
  calc B.fee W y z v = W.symbol v b :=
        (B.window W y z).bridge.cost_eq (W.rep0_mem hy) (W.rep0_mem hz)
          v (W.weight.restrict v.prolong) g
    _ = W.symbol v a := by
      rw [bval, eqn, W.symbol_mul, W.symbol_pow, W.nsmul_symbol, add_zero]

lemma mixed_diag (hy : B.Soluble W y) (hz : B.Soluble W z)
    (v : Place ℚ) {s t u : v.Completionˣ}
    (hs : B.Diagonal n y y s) (ht : B.Diagonal n y z (t/u))
    (e : W.symbol v s = W.symbol v t) :
    B.fee W y z v - B.fee W y y v = -W.symbol v u := by
  rw [B.fee_diag W hy hy v hs,B.fee_diag W hy hz v ht,W.symbol_div,e]
  abel

lemma fee_collision (hy : B.Soluble W y) (hz : B.Soluble W z)
    (p : Nat.Primes) (d : z.pt ℚ ≠ y.pt ℚ) (h : ∃ x, n • x = y.pt (O p))
    [IsLocalRing S] (j : O p →+* S) [IsLocalHom j] (b : ℤ →+* S)
    (m : z.over b = y.over b)
    (cond : ∀ s t : (O p)ˣ, j s = j t →
      W.symbol (finite p) (incU p s) = W.symbol (finite p) (incU p t))
    (u : ℚ_[p]ˣ) (hu : inc p (t (z.pt (O p) - y.pt (O p))) = u) :
    B.fee W y z (finite p) - B.fee W y y (finite p) = -W.symbol (finite p) u := by
  obtain ⟨_,hx⟩ := h
  obtain ⟨s,t,e,hs,ht⟩ := B.diagonal_collision d (inc p) hx j (Subsingleton.elim _ b) m u hu
  exact B.mixed_diag W hy hz (finite p) hs ht (cond s t e)

end Book

/-! ## The prime conductor formula -/

open BSDSpec.Conductor

def reduced (V : WeierstrassCurve ℤ) (q : Nat.Primes) :=
  V.map (algebraMap ℤ (ZMod q.val))

abbrev Mark.red (y : Mark V) (q : Nat.Primes) := y.pt (ZMod q.val)

section

variable {y z : Mark V}

/-- Two distinct points that meet precisely at q. -/
structure Collision (q : Nat.Primes) (y z : Mark V) : Prop where
  ne : z.pt ℚ ≠ y.pt ℚ
  red : z.red q = y.red q
  elsewhere (p : Nat.Primes) : p ≠ q → z.red p ≠ y.red p

lemma Collision.chart (m : Collision q y z) (ne : p ≠ q) :
    y.OnChart z (algebraMap ℤ (O p)) := by
  apply Mark.chart_of_disjoint _ _ m.ne
  apply aff_of_residue (modP p) (Subsingleton.elim _ (algebraMap ℤ (ZMod p.val)))
  rw [map_sub,Mark.map,Mark.map,aff_iff]
  exact sub_ne_zero.mpr (m.elsewhere p ne)

lemma Collision.near (m : Collision q y z) : Near (z.pt (O q) - y.pt (O q)) :=
  Book.collision_near (modP q) (Subsingleton.elim ..) m.red

lemma Collision.factor (m : Collision q y z) :
    ∃ (u : (O q)ˣ) (e : ℕ), t (z.pt (O q) - y.pt (O q)) = u * (q.val : O q)^e := by
  have h := ne_zero_of_map (Book.t_ne m.ne (inc q) m.near)
  have g : (t (z.pt (O q) - y.pt (O q)) : ℤ_[q]) ≠ 0 := h
  exact ⟨_,_,PadicInt.unitCoeff_spec g⟩

end

abbrev reduceUnit (q : Nat.Primes) := Units.map (modP q).toMonoidHom

lemma unit_symbol {χ : Character q n} (hc : W.Cyclo χ) (s : (O q)ˣ) :
    W.symbol (finite q) (incU q s) = -QModZ.ofZMod n (χ (reduceUnit q s)) := by
  apply hc.symbol_unit
  let f : LocalRes ℚ_[q] ≃+* ZMod q.val := PadicInt.residueField
  rw [ZMod.cast_eq_val]
  apply f.injective
  rw [map_natCast,ZMod.natCast_zmod_val]
  exact DFunLike.congr_fun PadicInt.toZMod_eq_residueField_comp_residue.symm s.val

structure Single (q : Nat.Primes) (a : QModZ) (f : Place ℚ → QModZ) : Prop where
  here : f (finite q) = a
  away (v : Place ℚ) : v ≠ finite q → f v = 0

lemma Single.sum {a f} (s : Single q a f) : ∑ᶠ v, f v = a :=
  (finsum_eq_single _ _ (fun v h => s.away v h)).trans s.here

namespace Book

variable {y z : Mark V}
variable {χ : Character q n} (hc : W.Cyclo χ)

include hc

lemma soluble_cyclo (hn : ¬ q.val ∣ n)
    {u} (hu : n • u = y.red q) : B.Soluble W y := by
  intro v
  change B.SolubleAt W y v
  cases v with
  | infinite i =>
    cases i
    exact B.soluble_split W hc.split
  | finite p =>
    change Nat.Primes at p
    by_cases e : p = q
    · subst p
      obtain ⟨x,h,_⟩ := y.divide_mod q hn u hu
      exact B.soluble_div W (finite q) (inc q) ⟨x,h⟩
    · exact B.soluble_unram W (hc.unram e)

lemma away_cyclo (hy : B.Soluble W y) (hz : B.Soluble W z)
    (c : ∀ p, p ≠ q → y.OnChart z (algebraMap ℤ (O p)))
    (v : Place ℚ) (e : v ≠ finite q) : B.fee W y z v = 0 := by
  cases v with
  | infinite i => cases i; exact B.fee_split W hy hz hc.split
  | finite p =>
    have d : p ≠ ratPlace q := by rintro rfl; exact e rfl
    exact B.fee_unram W hy hz (hc.unram d) (c _ d)

variable (hn : ¬ q.val ∣ n) {u : (sm V).pts (ZMod q.val)}

include hn

lemma leading (hu : n • u = y.red q) :
    ∃ a : (ZMod q.val)ˣ, ContactRatio (W := reduced V q) n u (y.red q) a.val ∧
      Single q (-QModZ.ofZMod n (χ a)) (B.fee W y y) := by
  have hy := B.soluble_cyclo W hc hn hu
  obtain ⟨x,hx,e⟩ := y.divide_mod q hn u hu
  obtain ⟨s,d,r⟩ := B.diagonal_ratio (inc q) hx (modP q) _ u e
  exact ⟨reduceUnit q s,r,
    (B.fee_diag W hy hy (finite q) d).trans (unit_symbol W hc s),
    B.away_cyclo W hc hy hy fun _ _ => y.chart_self _⟩

theorem formula_self [(reduced V q).IsElliptic]
    (hu : n • u = y.red q) (a : (ZMod q.val)ˣ)
    (r : ContactRatio (W := reduced V q) n u (y.red q) a.val) :
    B.Soluble W y ∧
      Single q (-QModZ.ofZMod n (χ a)) (B.fee W y y) ∧
      W.contact P (B.pt y) (B.pt y) = -QModZ.ofZMod n (χ a) := by
  obtain ⟨b,g,s⟩ := B.leading W hc hn hu
  obtain rfl := Units.ext (r.unique g)
  have hy := B.soluble_cyclo W hc hn hu
  exact ⟨hy,s,(B.fee_sum W hy hy).symm.trans s.sum⟩

theorem formula_mixed (hu : n • u = y.red q) (m : Collision q y z)
    (b : (O q)ˣ) (e : ℕ)
    (par : t (z.pt (O q) - y.pt (O q)) = b * (q.val : O q)^e) :
    B.Soluble W y ∧ B.Soluble W z ∧
      Single q (QModZ.ofZMod n (χ (reduceUnit q b)))
        (fun v => B.fee W y z v - B.fee W y y v) ∧
      W.contact P (B.pt y) (B.pt z - B.pt y) = QModZ.ofZMod n (χ (reduceUnit q b)) := by
  have hy := B.soluble_cyclo W hc hn hu
  have hz := B.soluble_cyclo W hc hn (hu.trans m.red.symm)
  refine ⟨hy,hz,?_⟩
  refine (fun s => ⟨s,(B.mixed_sum W hy hz).symm.trans s.sum⟩) ⟨?_,?_⟩
  · obtain ⟨x,hx,_⟩ := y.divide_mod q hn u hu
    let π : ℚ_[q]ˣ := Units.mk0 q.val (by exact_mod_cast q.prop.ne_zero)
    have num : inc q (t (z.pt (O q) - y.pt (O q))) = ((incU q b * π^e : ℚ_[q]ˣ) : ℚ_[q]) := by
      rw [par,map_mul,map_pow,map_natCast,Units.val_mul,Units.val_pow_eq_pow_val]
      rfl
    rw [B.fee_collision W hy hz q m.ne ⟨x,hx⟩ (modP q) _ m.red _ _ num,
        W.symbol_mul, unit_symbol W hc, W.symbol_pow,hc.symbol_uniformizer π rfl,
        smul_zero,add_zero,neg_neg]
    intro s w h
    rw [unit_symbol W hc,unit_symbol W hc,show reduceUnit q s = reduceUnit q w from Units.ext h]
  · intro v h
    rw [B.away_cyclo W hc hy hz (fun _ h => m.chart h) v h,
        B.away_cyclo W hc hy hy (fun _ _ => y.chart_self _) v h,sub_self]

end Book
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Contact
