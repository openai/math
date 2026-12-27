module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F.Hol.Denominator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskClean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Rational
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GK.Rail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Approx
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskTag
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Neighbors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Matches.MatchGal

/-!
# Tests on diagonal tags and conjugates

The residual fiber embeds in Kummer, with image defined over a fixed
scope independently of Q. We test flatness on a list with labels
independent of Q.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace GK
open Auto GF Geo Common Real Filter
open scoped LaurentSeries MatrixGroups

variable {p : Nat.Primes} {M : ℕ} [NeZero M]

def Diagonal (k : Khat) : Prop := ∃ a d, k = Khat.diag a d

namespace Diagonal

variable {k l : Khat}

lemma mul (h : Diagonal k) (g : Diagonal l) : Diagonal (k*l) := by
  obtain ⟨_,_,rfl⟩ := h
  obtain ⟨_,_,rfl⟩ := g
  exact ⟨_,_,Khat.diag_mul ..⟩

lemma inv (h : Diagonal k) : Diagonal k⁻¹ := by
  obtain ⟨_,_,rfl⟩ := h
  exact ⟨_,_,Khat.inv_diag ..⟩

lemma cyc (σ : CA) : Diagonal (Geo.D σ) := ⟨_,_,rfl⟩

lemma left (q : Nat.Primes) : Diagonal (tagL q) := ⟨_,_,rfl⟩

lemma right (q : Nat.Primes) : Diagonal (tagR q) := ⟨_,_,rfl⟩

lemma mem (h : Diagonal k) (N : ℕ) : k ∈ (Level.kZero N).compact := by
  obtain ⟨_,_,rfl⟩ := h
  exact Level.diag_mem_kZero _ _ _

end Diagonal

abbrev Sample (M : ℕ) [NeZero M] :=
  ↥(Set.range (fun k : {k // Diagonal k} => Khat.reduce M k))

def Sample.tag (i : Sample M) : Khat := i.property.choose

lemma Sample.diag (i : Sample M) : Diagonal i.tag := i.property.choose.property

namespace Rail
variable (R : Rail p M) {k l : Khat}

lemma same (hk : Diagonal k) (hl : Diagonal l)
    (e : Khat.reduce M k = Khat.reduce M l) :
    k⁻¹ * l ∈ R.U.compact := by
  change includeG _ ∈ (_ ⊓ _ : Level).sub
  rw [Level.sub_inf]
  exact ⟨(Level.mem_principal _).mpr (by rw [map_mul,map_inv,e,inv_mul_cancel]),
    (hk.inv.mul hl).mem _⟩

lemma sample (hk : Diagonal k) :
    ∃ i : Sample M, k⁻¹ * i.tag ∈ R.U.compact := by
  let i : Sample M := ⟨_, ⟨⟨k,hk⟩, rfl⟩⟩
  exact ⟨i, R.same hk i.diag i.property.choose_spec.symm⟩

omit [NeZero M] in
lemma away (hk : Diagonal k) (q : Nat.Primes) (h : M < q.val) :
    ∃ l, Diagonal l ∧ l q = 1 ∧ k⁻¹ * l ∈ R.U.compact := by
  obtain ⟨a,d,rfl⟩ := hk
  refine ⟨Khat.diag (Function.update a q 1) (Function.update d q 1), ⟨_,_,rfl⟩,
    by simp, Level.mem_compact.mpr (fun r => ?_)⟩
  by_cases e : r = q
  · subst r; simp [R.top q h]
  · simp [Function.update_of_ne e, GL2.diag_mul]

lemma width (hk : Diagonal k) : Width R.U (includeG k) M := by
  apply Width.of_upper R.pos
  have e : ratG (GQ.upper M) = includeG (Khat.upper M) := by simpa using rat_upper_int M
  rw [e, ← map_inv, ← map_mul, ← map_mul, U, Level.sub_inf]
  refine ⟨(Level.mem_principal _).mpr ?_, ?_⟩
  · simp
  · let s := (Level.kZero R.Q).compact
    exact s.mul_mem (s.mul_mem (hk.inv.mem _) (Level.upper_mem_kZero _ _)) (hk.mem _)

lemma separate (a b : E R.U)
    (h : ∀ i : Sample M, (R.width i.diag).series a = (R.width i.diag).series b) :
    a = b := by
  have test (i : Sample M) :
      E.eval (includeG i.tag) a = E.eval (includeG i.tag) b := by
    rw [← sub_eq_zero, ← map_sub, ← (R.width i.diag).series_zero, map_sub,h,sub_self]
  refine E.ext' fun t => ?_
  let k := Khat.diag t.detUnit 1
  obtain ⟨s,hs⟩ := G.approx_of_detUnit R.U (g := t) (h := includeG k) (by simp [k])
  obtain ⟨i,hi⟩ := R.sample (k := k) ⟨_,_,rfl⟩
  rw [← E.eval_same a hs, ← E.eval_same b hs, E.eval_rat,E.eval_rat,
    E.eval_same_int a hi,E.eval_same_int b hi,test]

end Rail

/-- One scope for the entire level family. -/
def scope (X : Start p) (M : ℕ) [NeZero M] : Scope where
  grp := (X.r.toMonoidHom.comp autRat).toHomUnits.ker ⊓ ((Khat.reduce M).comp Geo.D).ker

abbrev Label (X : Start p) (M : ℕ) [NeZero M] :=
  Sample M × (scope X M).Index

namespace Rail

variable (R : Rail p M) (X : Start p)

/-- Image condition for the residual fiber in Kummer. -/
def From (y : Kummer p R.U) : Prop :=
  ∃ x : X.H, X.Residual x ∧ Matches x y

variable {R X}

namespace From

variable {y : Kummer p R.U} (h : R.From X y)
include h

omit [NeZero M] in
lemma gal (σ : CA) : R.From X (σ • y) :=
  let ⟨_,hx,g⟩ := h
  ⟨_, hx.gal _, g.gal (.prime _) R.marked σ⟩

lemma fixed (σ : CA) (hs : σ ∈ (scope X M).grp) : σ • y = y :=
  let ⟨_,hx,g⟩ := h
  (g.gal_fixed (.prime _) R.marked σ).mpr (hx.kernel _ (congrArg Units.val hs.1))

omit [NeZero M] in
lemma clean : y.Clean ℂ :=
  let ⟨_,_,g⟩ := h
  g.clean (.prime _) R.marked

omit [NeZero M] in
lemma ticket (k : Khat) : ∃ f, Ticket y k f :=
  let ⟨_,_,g⟩ := h
  g.ticket (.prime _) R.marked k

lemma steady {k : Khat} {f} (t : Ticket y k f) (hk : Diagonal k) :
    Steady (scope X M) ((R.width hk).series f) := by
  intro σ hs
  have q := F.q_gal σ ((R.width hk).hasQ f)
  rw [t.fixed σ (h.fixed _ hs)] at q
  · exact q.unique ((R.width hk).hasQ f)
  · apply R.same hk ((Diagonal.cyc σ).mul hk)
    have d : Khat.reduce M (Geo.D σ) = 1 := hs.2
    rw [map_mul,d,one_mul]

omit [NeZero M] in
lemma scalar (q : Nat.Primes) (hq : M < q.val) :
    ∃ c : ℕ, Kum.map (corr_hecke (R.top q hq)).prod y = c • y := by
  obtain ⟨x,hx,g⟩ := h
  have ne : q ≠ p := by rintro rfl; exact hq.not_ge R.le
  have w := g.hecke (R.top q hq)
  rw [← X.t_frob ne (g.fixed.fixedAt (R.top q hq)), hx.2] at w
  exact ⟨_,w.right (g.nsmul _) (.prime _)⟩

end From

variable (R X)

omit [NeZero M] in
private lemma emb (x : Y X R.U) :
    ∃ y : Kummer p R.U, Matches x.val y :=
  exists_match (.prime _) R.marked x.2.2 x.2.1.1

@[no_expose]
def symbol : Y X R.U →+ Kummer p R.U where
  toFun x := (R.emb X x).choose
  map_zero' := (R.emb X 0).choose_spec.right .zero (.prime _)
  map_add' x y := (R.emb X (x+y)).choose_spec.right
    ((R.emb X x).choose_spec.add (R.emb X y).choose_spec) (.prime _)

omit [NeZero M] in
lemma symbol_from (x : Y X R.U) : R.From X (R.symbol X x) :=
  ⟨_, x.2.1, (R.emb X x).choose_spec⟩

omit [NeZero M] in
lemma symbol_injective : Function.Injective (R.symbol X) :=
  fun x y e => Subtype.ext (((R.emb X x).choose_spec.iff_eq
    (R.emb X y).choose_spec (.prime _)).mpr e)

variable {k l : Khat}

/-- Test a Kummer class at a diagonal tag. -/
def test (hk : Diagonal k) : Kummer p R.U →+ Wild p :=
  Kum.map ((R.width hk).disk p)

lemma test_same (hk : Diagonal k) (hl : Diagonal l) (e : k⁻¹ * l ∈ R.U.compact) :
    R.test hk = R.test hl := by
  have a : (R.width hk).disk p = (R.width hl).disk p := AlgHom.ext fun f =>
    (R.width hk).equal_disk (by rw [E.eval_same_int f e]; exact (R.width hl).disk_q p f)
  rw [test,a,test]

/-- Test a residual class at a label. -/
def tests (j : Label X M) : Y X R.U →+ Wild p :=
  (R.test j.1.diag).comp ((DistribMulAction.toAddMonoidEnd _ _ j.2.out).comp (R.symbol X))

lemma tests_apply (j : Label X M) (x : Y X R.U) :
    R.tests X j x = R.test j.1.diag (j.2.out • R.symbol X x) := rfl

lemma all_tests {d : ℕ} {x : Y X R.U} (h : Together (scope X M) (R.tests X) d x)
    (σ : CA) (hk : Diagonal k) :
    Flat ((scope X M).localGrp p) d (R.test hk (σ • R.symbol X x)) := by
  obtain ⟨i,hi⟩ := R.sample hk
  obtain ⟨j,τ,ht,rfl⟩ := (scope X M).mod σ
  rw [mul_smul,(R.symbol_from X x).fixed _ ht,R.test_same hk i.diag hi]
  exact h (i,j)

/-! ### The Hecke step

With variable for width M q, the expansion at each finite neighbor
is a spin of a single test (at a shifted diagonal tag); at the other
neighbor it is a double dilation of a test. We transport this identity
to Kummer over the disk, then compare defects. -/

private lemma mer_prod {d : ℕ} (hd : 0 < d) {ι : Type} (S : Finset ι)
    {f : ι → Mer} {s : ι → ℂ⸨X⸩} (h : ∀ i, (f i).HasQ d (s i)) :
    (∏ i ∈ S, f i).HasQ d (∏ i ∈ S, s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Mer.q_one hd
  | @insert i S hn ih => rw [Finset.prod_insert hn, Finset.prod_insert hn]; exact (h i).mul ih

private lemma neighbor_formula (y : Kummer p R.U) (q : Nat.Primes)
    (hq : M < q.val) (hk : Diagonal k) (h1 : k q = 1) :
    ∃ (c : ZMod q → ℂˣ) (hc : ∀ i, (c i : ℂ)^q.val = 1),
      let hkL := (Diagonal.left q).inv.mul hk
      let hkR := (Diagonal.right q).inv.mul hk
      let D : Wild p →+ Wild p := Kum.map (DiskFrac.dilate q.val)
      D (R.test hk (Kum.map (corr_hecke (R.top q hq)).prod y)) =
        D (D (R.test hkR y)) +
        ∑ i, Kum.map (DiskFrac.rotate (c i) (rot_norm (hc i) q.property.pos)) (R.test hkL y) := by
  choose b hb hi using exists_lift_dvd (R.good q hq)
  let c (i) := spin (M*q.val) (b i)
  have hc (i) : (c i : ℂ)^q.val = 1 :=
    spin_pow _ _ R.pos (dvd_trans (by exact_mod_cast R.dvd) (hb i))
  refine ⟨c,hc,?_⟩
  intro hkL hkR D
  obtain ⟨f,r⟩ := y.rep_exists
  let dil := DiskFrac.dilate (q := p) q.val
  let rot (i) := DiskFrac.rotate (q := p) (c i) (rot_norm (hc i) q.property.pos)
  have rt := ((r.map (corr_hecke (R.top q hq)).prod).map ((R.width hk).disk p)).map dil
  have rn := ((r.map ((R.width hkR).disk p)).map dil).map dil
  have rs := Kum.Rep.sum (s := Finset.univ)
    (fun i _ => (r.map ((R.width hkL).disk p)).map (rot i))
  refine rt.unique (rn.add rs) ?_
  rw [← (R.width hk).disk_mul]
  apply Width.equal_disk
  rw [Corr.eval_prod,Fintype.prod_option,map_mul,map_prod,map_mul,map_prod]
  apply Mer.HasQ.mul
  · rw [DiskFrac.complexLaur_dilate,DiskFrac.complexLaur_dilate,Width.complexLaur_disk]
    exact (hasQ_neighbor_none h1 (R.width hkR) f).dilate q.val
  · apply mer_prod (NeZero.pos _)
    intro i
    rw [DiskFrac.complexLaur_rotate,Width.complexLaur_disk]
    exact hasQ_neighbor_some h1 (R.good q hq) R.principal (hb i) (hi i) (R.width hkL) f

lemma free (d : ℕ) (hd : 0 < d) (q : Nat.Primes) (hq : M < q.val) (dvd : q.val ∣ d)
    (x : Y X R.U) (h : Together (scope X M) (R.tests X) d x) :
    Together (scope X M) (R.tests X) (d+1) x := by
  rintro ⟨i,j⟩
  obtain ⟨l,hl,h1,e⟩ := R.away i.diag q hq
  let k := tagL q * l
  have hk : Diagonal k := (Diagonal.left q).mul hl
  have hkL := (Diagonal.left q).inv.mul hk
  have hkR := (Diagonal.right q).inv.mul hk
  let y := j.out • R.symbol X x
  have hy : R.From X y := (R.symbol_from X x).gal _
  have flat {a : Khat} (ha : Diagonal a) :
      Flat ((scope X M).localGrp p) d (R.test ha y) := R.all_tests X h _ ha
  obtain ⟨u,hu⟩ := hy.scalar q hq
  obtain ⟨c,hc,eq⟩ := R.neighbor_formula y q hq hk (by simp [k,h1])
  dsimp only at eq
  rw [hu,map_nsmul,map_nsmul] at eq
  change Flat _ _ (R.test i.diag y)
  rw [R.test_same i.diag hkL (by simpa [k] using e)]
  have cd (i) : (c i : ℂ)^d = 1 := by
    obtain ⟨_,e'⟩ := dvd
    rw [e',pow_mul,hc,one_pow]
  refine (flat hkL).step_rotate hd ?_ c cd ?_
  · rw [ZMod.card, Nat.prime_dvd_prime_iff_eq p.property q.property]
    exact (R.le.trans_lt hq).ne
  · rw [← sub_eq_iff_eq_add'.mpr eq]
    refine Flat.sub (((flat hk).dilate_step _ hd q.property.one_lt).nsmul d.succ_pos u) ?_ d.succ_pos
    exact (((flat hkR).dilate_step _ hd q.property.one_lt).mono d.le_succ).dilate_step
      _ hd q.property.one_lt

/-! ### Initial flatness from clean Kummer -/

variable {R X} {y : Kummer p R.U}

lemma From.flat (h : R.From X y) (hk : Diagonal k) :
    Flat ((scope X M).localGrp p) 1 (R.test hk y) := by
  obtain ⟨f,t⟩ := h.ticket k
  obtain ⟨u,n,c,r,s⟩ := DiskFrac.clean_unit p.property.pos
    (h.clean.map ((R.width hk).disk p)) (t.rep.map _)
  refine ⟨_,u,⟨n.le,c,fun i hi hd => (show False by omega).elim⟩,rfl,r,fun σ hs => s σ ?_⟩
  apply DiskFrac.complexLaur_injective
  rw [DiskFrac.complexLaur_gq,Width.complexLaur_disk]
  refine Eq.trans ?_ (h.steady t hk (atGal p σ) hs)
  ext i
  rw [laurMap_coeff, coeffMap_coeff]
  rfl

lemma start (R : Rail p M) (X : Start p) (x : Y X R.U) :
    Together (scope X M) (R.tests X) 1 x :=
  fun j => ((R.symbol_from X x).gal _).flat j.1.diag

/-! ### Tickets to the terminal bound -/

/-- Coefficientwise conjugate uses tag (D σ)⁻¹ k. -/
lemma sigma_series (hk : Diagonal k) (σ : CA) (f : E R.U) :
    coeffMap σ ((R.width hk).series f) =
    (R.width ((Diagonal.cyc σ).inv.mul hk)).series (E.gal _ σ f) := by
  symm
  apply (Width.hasQ _ _).unique
  rw [E.eval_gal_int,mul_inv_cancel_left]
  exact F.q_gal σ ((R.width hk).hasQ f)

private lemma shear_gamma (N : ℕ) :
    shear N ∈ CongruenceSubgroup.Gamma N := by
  rw [CongruenceSubgroup.Gamma_mem']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear]

lemma From.arch (h : R.From X y) {f : E R.U} (r : y.Rep f) (hk : Diagonal k)
    (hol : (E.eval (includeG k) f).Hol) :
    ∃ t : ℂ⸨X⸩, t^p.val = (R.width hk).series f ∧
      ∃ g : Mer, g.HasQ M t ∧ Law (R.Q*p.val) 0 g := by
  obtain ⟨g,e⟩ : ∃ g : Mer, g^p.val = readAt (includeG k) f := by
    obtain ⟨_,_,m⟩ := h
    obtain ⟨_,s⟩ := m.links.rep p.property.pos r
    exact ⟨_, s.root _ ((0:ℚ) : OnePoint ℚ)⟩
  obtain ⟨t,ht⟩ := h.clean.root p.property.pos r e (R.width hk)
  have tp := ht.pow p.val
  rw [e,readAt_def] at tp
  refine ⟨t,tp.unique ((R.width hk).hasQ f),g,ht, Law.root ?_⟩
  rw [e,readAt_def]
  refine ⟨hol, ?_⟩
  rw [← F.mer_slash,E.eval_level R.principal f k _ (shear_gamma _),pow_zero,one_mul]

lemma From.host (h : R.From X y) {f : E R.U} (t : Ticket y k f) (hk : Diagonal k) :
    Hosts (scope X M) p M (R.Q*p.val) ((R.width hk).series f) := by
  refine ⟨h.steady t hk,t.lead _,?_,fun σ => ?_⟩
  · obtain ⟨c,hc,i⟩ := (t.hol k).denominator ((R.width hk).hasQ f) (t.algebraic _)
    refine ⟨c,hc,fun j => ?_⟩
    rw [← nsmul_eq_mul, HahnSeries.coeff_smul, nsmul_eq_mul]
    exact i j
  · rw [sigma_series hk]
    apply (h.gal σ).arch (t.rep.gal σ) ((Diagonal.cyc σ).inv.mul hk)
    rw [E.eval_gal_int]
    exact (t.hol _).gal σ

lemma From.pass (h : R.From X y) {f : E R.U} (r : y.Rep f) {N : ℕ}
    (hflat : ∀ (σ : CA) {l} (hl : Diagonal l),
      Flat ((scope X M).localGrp p) (scale N ^ 2) (R.test hl (σ • y))) (hk : Diagonal k) :
    Pass (scope X M) p N ((R.width hk).series f) := by
  have rep {b : Kummer p R.U} {a} {l} (ha : b.Rep a) (hl : Diagonal l) (q : Nat.Primes) :
      Reports ((R.width hl).series a) (Kum.map ((R.width hl).disk q) b) :=
    ⟨_,ha.map _,Width.complexLaur_disk ..⟩
  constructor
  · intro q n σ
    rw [sigma_series hk]
    have hl := (Diagonal.cyc σ).inv.mul hk
    rw [← DiskFrac.clean_zero ((Power.prime p).primeTo n)
      ((h.gal σ).clean.map ((R.width hl).disk q))]
    exact rep (r.gal σ) hl q
  · intro σ
    rw [sigma_series hk]
    have hl := (Diagonal.cyc σ).inv.mul hk
    exact ⟨_,rep (r.gal σ) hl p,hflat σ hl⟩

lemma last (R : Rail p M) (X : Start p) :
    let N := R.Q * p.val
    TerminalBound (scope X M) p M N →
      Nat.card {x // Together (scope X M) (R.tests X) (scale N ^ 2) x} ≤
        scale N ^ (7 * Nat.card (Sample M)) := by
  intro N term
  refine term (E R.U) _ (fun x => R.symbol X x.val)
    (Sample M) (fun i => (R.width i.diag).series)
    (fun _ _ e => Subtype.ext (R.symbol_injective X e))
    ?_ R.separate (fun i => ⟨_, (R.width i.diag).series_j⟩) ?_
  · intro a
    exact ⟨a.recip, E.ext' fun _ => by simp⟩
  · intro x i
    have s := R.symbol_from X x.val
    obtain ⟨f,t⟩ := s.ticket i.tag
    exact ⟨f,t.rep, s.host t i.diag, s.pass t.rep (fun σ => R.all_tests X x.2 σ) i.diag⟩

end Rail

lemma strategy (X : Start p) (M : ℕ) [NeZero M] : Strategy X M :=
  ⟨scope X M, Label X M, inferInstance, 7 * Nat.card (Sample M), fun R =>
    ⟨R.tests X, R.start X, R.free X, R.last X⟩⟩

end GK
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
