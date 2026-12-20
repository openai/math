module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.PB
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CrystallineCohomology.Scalar
import OAI.RingTheory.Frobenius.Etale

/-!
# p-adic lifting with a p-basis

Let R be p-torsion free with R/p presented by `r : R → k`; suppose
k has a single unit p-basis element, with specified lift in R.
Any map from R into S/p, with S p-adically complete, lifts uniquely
to a map into S on prescribing the value on this parameter.

Indeed, consider a square-zero thickening B→R with kernel killed by p.
Then B is the pullback of R along B/p→k. The latter map has a unique
section on specifying the parameter (by the p-basis). This proves
the unique lifting property for such thickenings, giving the result
on passing to the limit.
-/

public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.PB
open OAI.NumberTheory.Transcendence Crystal Function

variable {p : ℕ} [Fact p.Prime] {R k B S : Type}
  [CommRing R] [CommRing k] [CommRing B] [CommRing S]
  {r : R →+* k} {t : R} (h : PB p (r t))
  (regular : IsRegular (p : R)) (red : Reduction p r)

include h regular red

private lemma split (q : B →+* R) (surj : Surjective q)
    (ker : ∀ b, q b = 0 → b^2 = 0 ∧ (p : B) * b = 0)
    (u : B) (eq : q u = t) :
    ∃! g : R →+* B, (∀ x, q (g x) = x) ∧ g t = u := by
  let m := ModPower.mk p (R := B) 1
  have hm : Reduction p m := Reduction.mk_modPower ..
  let a := hm.lift (r.comp q) h.char
  have am (b) : a (m b) = r (q b) := hm.lift_π ..
  have lift (x y) (e : a y = r x) : ∃ b, q b = x ∧ m b = y := by
    obtain ⟨b,rfl⟩ := hm.surjective y
    rw [am, eq_comm, red.eq_iff] at e
    obtain ⟨z,hz⟩ := e
    obtain ⟨c,rfl⟩ := surj z
    exact ⟨p * c + b, by rw [map_add, map_mul, map_natCast, ← hz, sub_add_cancel],
      by rw [map_add, map_mul, map_natCast, hm.kill, zero_mul, zero_add]⟩
  have both (b) (hq : q b = 0) (he : m b = 0) : b = 0 := by
    obtain ⟨c,rfl⟩ := hm.eq_zero.mp he
    rw [map_mul, map_natCast] at hq
    exact (ker c (regular.left (hq.trans (mul_zero _).symm))).2
  have ext {b c} (hq : q b = q c) (he : m b = m c) : b = c :=
    sub_eq_zero.mp (both _ (by rw [map_sub, hq, sub_self]) (by rw [map_sub, he, sub_self]))
  have asurj : Surjective a := by
    intro z
    obtain ⟨x,rfl⟩ := red.surjective z
    obtain ⟨b,rfl⟩ := surj x
    exact ⟨_,am b⟩
  have aker (y) (e : a y = 0) : y^p = 0 := by
    obtain ⟨b,hb,rfl⟩ := lift 0 y (e.trans (map_zero _).symm)
    rw [← map_pow, pow_eq_zero_of_le (Fact.out (p := p.Prime)).two_le (ker b hb).1, map_zero]
  have := h.exp
  have := OAI.RingTheory.Frobenius.IsFrobeniusExponent.of_cast_eq_zero_prime hm.kill
  obtain ⟨s,⟨hs,ht⟩,uniq⟩ := h.basis.existsUnique_lift_of_isFrobeniusExponent a asurj aker
    (.id k) (fun _ => m u) (fun _ => by rw [am, eq]; rfl)
  choose g hg gm using fun x => lift x _ (DFunLike.congr_fun hs (r x))
  let g' : R →+* B := {
    toFun := g
    map_one' := by apply ext <;> simp [hg, gm]
    map_mul' _ _ := by apply ext <;> simp [hg, gm]
    map_zero' := by apply ext <;> simp [hg, gm]
    map_add' _ _ := by apply ext <;> simp [hg, gm]
  }
  refine ⟨g', ⟨hg, ext ((hg t).trans eq.symm) ((gm t).trans (ht ()))⟩, ?_⟩
  rintro f ⟨hf,ft⟩
  let s' := red.lift (m.comp f) hm.kill
  have val (x) : s' (r x) = m (f x) := red.lift_π ..
  have un : s' = s := by
    refine uniq _ ⟨RingHom.ext ?_, fun _ => (val t).trans (congrArg m ft)⟩
    intro y
    obtain ⟨x,rfl⟩ := red.surjective y
    rw [RingHom.comp_apply, val, am, hf, RingHom.id_apply]
  refine RingHom.ext fun x => ext ((hf x).trans (hg x).symm) ?_
  change m (f x) = m (g x)
  rw [gm, ← un, val]

lemma lift_step (q : B →+* S) (surj : Surjective q)
    (ker : ∀ b, q b = 0 → b^2 = 0 ∧ (p : B) * b = 0)
    (f : R →+* S) (u : B) (eq : q u = f t) :
    ∃! g : R →+* B, q.comp g = f ∧ g t = u := by
  let C := (q.comp (RingHom.snd R B)).eqLocus (f.comp (RingHom.fst R B))
  let a := (RingHom.fst R B).comp C.subtype
  let b := (RingHom.snd R B).comp C.subtype
  have ab (c : C) : q (b c) = f (a c) := c.2
  have ha : Surjective a := by
    intro x
    obtain ⟨y,hy⟩ := surj (f x)
    exact ⟨⟨(x,y),hy⟩,rfl⟩
  have ext {c d} (e : a c = a d) (e' : b c = b d) : c = d :=
    Subtype.ext (Prod.ext e e')
  have ka (c) (hc : a c = 0) : c^2 = 0 ∧ (p : C) * c = 0 := by
    obtain ⟨e,e'⟩ := ker (b c) (by rw [ab, hc, map_zero])
    constructor <;> apply ext <;> simp [e,e',hc]
  obtain ⟨g,⟨hg,gt⟩,un⟩ := h.split regular red a ha ka ⟨(t,u),eq⟩ rfl
  refine ⟨b.comp g, ⟨RingHom.ext ?_, congrArg b gt⟩, ?_⟩
  · intro x; rw [RingHom.comp_apply, RingHom.comp_apply, ab, hg]
  · rintro v ⟨hv,vt⟩
    let g' := ((RingHom.id R).prod v).codRestrict C (DFunLike.congr_fun hv)
    exact congrArg b.comp (un g' ⟨fun _ => rfl, ext rfl vt⟩)

open ModPower

private lemma lift_adic_mod [IsAdicComplete (powerIdeal p S) S]
    (f : R →+* ModPower p S 1) (u) (eq : ModPower.mk p 1 u = f t) :
    ∃! g : R →+* S, (ModPower.mk p 1).comp g = f ∧ g t = u := by
  have := subsingleton_zero p S
  let P (n) (g : R →+* ModPower p S n) :=
    (∀ hn : 1 ≤ n, (down p hn).comp g = f) ∧ g t = ModPower.mk p n u
  have mono {m n} (e : m ≤ n) {g} (hg : P n g) : P m ((down p e).comp g) := by
    constructor
    · intro hm; ext; rw [RingHom.comp_apply, RingHom.comp_apply, down_down]
      exact DFunLike.congr_fun (hg.1 (hm.trans e)) _
    · rw [RingHom.comp_apply, hg.2, down_mk]
  have ex (n) : ∃! g, P n g := by
    induction n with
    | zero => exact ⟨(down p (Nat.zero_le _)).comp f,
        ⟨fun hn => by omega, Subsingleton.elim ..⟩,
        fun _ _ => RingHom.ext fun _ => Subsingleton.elim ..⟩
    | succ n ih =>
      by_cases hn : n = 0
      · subst n
        exact ⟨f,⟨fun _ => by rw [down_refl, RingHom.id_comp], eq.symm⟩, fun _ hg =>
          by simpa [down_refl] using hg.1 le_rfl⟩
      obtain ⟨g,hg,un⟩ := ih
      have ker (b : ModPower p S (n+1)) (hb : down p (Nat.le_succ n) b = 0) :
          b^2 = 0 ∧ ↑p * b = 0 := by
        obtain ⟨c,rfl⟩ := (down_eq_zero ..).mp hb
        rw [mul_pow, ← pow_mul, pow_eq_zero_of_le (show n+1 ≤ n*2 by omega) (ModPower.pow_eq_zero ..),
          ← mul_assoc, ← pow_succ', ModPower.pow_eq_zero, zero_mul, zero_mul]
        exact ⟨rfl,rfl⟩
      obtain ⟨v,⟨dv,vt⟩,uv⟩ := h.lift_step regular red _ (down_surjective p (Nat.le_succ n))
        ker g (ModPower.mk p (n+1) u) (by rw [down_mk, hg.2])
      refine ⟨v, ⟨fun _ => ?_, vt⟩, fun w hw => uv w
        ⟨un _ (mono (Nat.le_succ n) hw), hw.2⟩⟩
      rw [← hg.1 (by omega), ← dv]
      ext; rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, down_down]
  choose g hg un using ex
  have c (x) : Compatible fun n => g n x := compatible_of_succ _ (fun n =>
    DFunLike.congr_fun (un n _ (mono (Nat.le_succ n) (hg _))) x)
  refine ⟨limitHom g c, ⟨?_,?_⟩, ?_⟩
  · ext x
    rw [RingHom.comp_apply, mk_limitHom]
    exact DFunLike.congr_fun (by simpa [down_refl] using (hg 1).1 le_rfl) x
  · apply ModPower.ext p
    intro n; rw [mk_limitHom, (hg n).2]
  · rintro v ⟨hv,vt⟩
    ext x
    apply ModPower.ext p
    intro n
    rw [mk_limitHom]
    refine DFunLike.congr_fun (un n ((ModPower.mk p n).comp v)
      ⟨fun _ => ?_, congrArg _ vt⟩) x
    rw [← RingHom.comp_assoc, down_comp_mk, hv]

variable [IsAdicComplete (powerIdeal p S) S] {s : S →+* B}

lemma lift_adic (hs : Reduction p s)
    (f : R →+* B) (u) (eq : s u = f t) :
    ∃! g : R →+* S, s.comp g = f ∧ g t = u := by
  let m := ModPower.mk p (R := S) 1
  have hm : Reduction p m := Reduction.mk_modPower ..
  let a := hs.lift m hm.kill
  have as' (x) : a (s x) = m x := hs.lift_π ..
  have ia : Injective a := by
    intro x y e
    obtain ⟨x,rfl⟩ := hs.surjective x
    obtain ⟨y,rfl⟩ := hs.surjective y
    rw [as', as', hm.eq_iff] at e
    exact hs.eq_iff.mpr e
  obtain ⟨g,⟨hg,gt⟩,un⟩ := h.lift_adic_mod regular red (a.comp f) u
    ((as' _).symm.trans (congrArg a eq))
  refine ⟨g, ⟨RingHom.ext (fun x => ia ((as' _).trans (DFunLike.congr_fun hg x))), gt⟩,
    fun v hv => un v ⟨RingHom.ext ?_, hv.2⟩⟩
  intro x
  exact (as' _).symm.trans (congrArg a (DFunLike.congr_fun hv.1 x))

lemma ext_adic (hs : Reduction p s)
    {f g : R →+* S} (e : s.comp f = s.comp g) (eq : f t = g t) :
    f = g :=
  (h.lift_adic regular red hs (s.comp g) (g t) rfl).unique ⟨e,eq⟩ ⟨rfl,rfl⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Syn.PB
