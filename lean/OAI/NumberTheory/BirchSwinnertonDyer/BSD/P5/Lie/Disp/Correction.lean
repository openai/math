module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Disp.Fit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Weight.Weight

/-!
# Correcting the archimedean displacement formula

For thickness two, lift each division point to Z over the formal coefficient
ring, forming a corrected pair weight via path increments of the logarithm.
It still fits the archimedean approximation (the change only contributes
fault errors, controlled by Taylor and the bilinear bounds on both sides),
and has uniformly clear arithmetic action (for increments we telescope
along multiplication by p). The p comparison will come later.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Disp
open Common PathBand Ops

local notation "Ω" => AlgebraicClosure ℚ


private theorem res_sq : (RingHom.ker Formal.res)^2 = ⊥ := by
  rw [sq,←le_bot_iff,Ideal.mul_le]
  exact fun _ hx _ hy => Formal.square_zero hx hy

variable {p : Nat.Primes} {O : Ops p} {G : GS ℚ} {s : Set (G.pts Ω)}
variable {I : Type}

namespace Stage

variable (D : Stage G s) {V : Shape} {B : PathBand O V}

def plain (i : Spot G s) := Formal.canon.comp (D.y i)

theorem raised (i : Spot G s) :
    ∃ f : D.Z →ₐ[ℚ] Formal, Formal.res.comp f = D.y i ∧
      ∀ v, f (D.X v) = Formal.lift (D.y i (D.X v)) :=
  D.lift i Formal.res res_sq (AlgHom.id ℚ Ω) _ (fun _ => Formal.res_lift _)

/-- Formal lift via generators of Z. -/
def hat (i : Spot G s) : D.Z →ₐ[ℚ] Formal :=
  (D.raised i).choose

theorem res_hat (i) : Formal.res.comp (D.hat i) = D.y i :=
  (D.raised i).choose_spec.1

private theorem hat_X (i v) : D.hat i (D.X v) = Formal.lift (D.y i (D.X v)) :=
  (D.raised i).choose_spec.2 v

private theorem van_hat (i a) : Formal.res (D.hat i a - D.plain i a) = 0 := by
  rw [map_sub, ←AlgHom.comp_apply, res_hat]
  simp [plain]


theorem hat_clear [O.Background] (hs : B.ScalarLaws) (a : D.Z) :
    O.AClear (fun i => B.act.arith (D.hat i a)) := by
  induction a using D.induction with
  | cast c =>
    simp only [AlgHom.commutes]
    exact .const _
  | add a b ia ib => simp only [map_add]; exact ia.add ib
  | mul a v ia =>
    simp only [map_mul,hat_X]
    exact ia.mul (hs.lift_clear _ (D.bounded _))

private theorem plain_tame (hs : B.ScalarLaws) (a : D.Z) :
    O.Tame (fun _ => 0) (fun i => O.Rm (B.act.arith (D.plain i a))) := by
  obtain ⟨C,hC,h⟩ := (D.bounded a).1
  change O.Tame _ (fun i => O.Rm (B.act.alpha (D.y i a)))
  simp only [← hs.theta_eval]
  exact hs.theta_tame _ C (fun i γ => h i γ.emb)

private theorem delta [O.Laws] [O.Complete] (hs : B.ScalarLaws) (a : D.Z) :
    Delta B (fun i => D.hat i a - D.plain i a) := by
  refine ⟨fun _ => D.van_hat ..,?_⟩
  simp only [map_sub]
  refine Weight.sub ?_ (D.plain_tame hs a)
  induction a using D.induction with
  | cast c =>
    simpa only [AlgHom.commutes] using (D.plain_tame hs (algebraMap ℚ _ c))
  | add a b ia ib => simp only [map_add]; exact ia.add ib
  | mul a v ia =>
    simp only [map_mul,hat_X,Rm_mul]
    exact ia.tmul (hs.lift_tame _ (D.bounded _))

theorem pair_clear [O.Background] (hs : B.ScalarLaws)
    (x y : I → Spot G s) (b : D.Duo) :
    O.AClear (fun i => B.act.arith (twin (D.hat (x i)) (D.hat (y i)) b)) := by
  induction b using _root_.TensorProduct.inductionOn with
  | tmul a b =>
    simp only [twin_pure,map_mul]
    exact ((D.hat_clear hs a).reindex x).mul ((D.hat_clear hs b).reindex y)
  | add a b ia ib => simp only [map_add]; exact ia.add ib

private theorem res_pt (i) :
    G.mapPts Formal.res (G.mapPts (D.hat i) D.pt) = i.1 := by
  rw [GS.mapPts_mapPts,D.res_hat,D.point]

variable (d : Differential G)

def bill (m : ℕ) (x : Spot G s) : Formal := D.dm d m (D.hat x)

private theorem bill_eq [G.Separated] (m : ℕ) (x : Spot G s) (h : m • x.1 = 0) :
    D.bill d m x = m • twin (D.plain x) (D.hat x) (D.Q d) := by
  apply D.dm_correct _ _ _ res_sq (fun _ => D.van_hat ..)
  rw [plain, ←GS.mapPts_mapPts, D.point, ←map_nsmul, h, map_zero]

/-- Corrected pair value. -/
def z (m : ℕ) (x y : Spot G s) : Formal :=
  m • twin (D.hat x) (D.hat y) (D.Q d) - (D.bill d m y - D.bill d m x)


variable [G.Separated] [O.Background]

private theorem clears (hs : B.ScalarLaws) (hs0 : 0 ∈ s) :
    ∃ r : ℕ, 0 < r ∧ ∀ n : ℕ, ∀ x : Spot G s, p.val^n • x.1 = 0 →
      O.AI (r • B.act.arith (D.bill d (p.val^n) x)) := by
  obtain ⟨r₀,h₀,h⟩ := D.hat_clear hs (d.val D.pt)
  obtain ⟨r₁,h₁,h'⟩ := D.pair_clear hs Prod.fst Prod.snd (D.step d p.val)
  refine ⟨r₀*r₁, by positivity, fun n => ?_⟩
  induction n with
  | zero =>
    simp only [pow_zero,one_smul]
    intro x hx
    rw [bill,D.dm_one _ _ res_sq (fault_le_ker _ ((D.res_pt x).trans hx))]
    exact (h x).of_dvd (dvd_mul_right ..)
  | succ n ih =>
    rw [pow_succ]
    intro x hx
    rw [mul_smul] at hx
    let y : Spot G s := ⟨p.val • x.1,p.val^n,pow_pos p.prop.pos _,hx.symm ▸ hs0⟩
    rw [bill, D.dm_step _ _ (D.hat y) res_sq,
      map_add,map_nsmul,smul_add,smul_comm _ (p.val ^ n)]
    · exact (ih y hx).add (((h' (x,y)).of_dvd (dvd_mul_left ..)).nsmul _)
    · apply fault_le_ker; rw [map_nsmul,D.res_pt]; exact hx
    · apply fault_le_ker; rw [map_sub,map_nsmul,D.res_pt,D.res_pt]; exact sub_self _


private theorem bill_clear (hs : B.ScalarLaws) (hs0 : 0 ∈ s)
    (n : I → ℕ) (x : I → Spot G s) (hx : ∀ i, mord p (n i) • (x i).1 = 0) :
    O.AClear (fun i => B.act.arith (D.bill d (mord p (n i)) (x i))) := by
  obtain ⟨r,hr,h⟩ := D.clears d hs hs0
  exact ⟨r,hr,fun i => h _ _ (hx i)⟩

theorem z_clear (hs : B.ScalarLaws) (hs0 : 0 ∈ s)
    (n : I → ℕ) (x y : I → Spot G s)
    (hx : ∀ i, mord p (n i) • (x i).1 = 0) (hy : ∀ i, mord p (n i) • (y i).1 = 0) :
    O.AClear (fun i => B.act.arith (D.z d (mord p (n i)) (x i) (y i))) := by
  simp only [z,map_sub,map_nsmul]
  exact ((D.pair_clear hs x y _).nsmul _).sub
    ((D.bill_clear _ hs hs0 _ _ hy).sub (D.bill_clear _ hs hs0 _ _ hx))

end Stage

namespace Stops

variable [G.IsSplitSemiAV] {a : Shape} {M : OneMotive G a}
    {B : PathBand O M.shape} {n : I → ℕ} {P : I → Chunk B}
    (S : Stops M s n P) (D : Stage G s)

def weights [G.Separated] (l : Module.Dual ℚ G.Lie) : OnPairs P Formal :=
  fun i j k => D.z (diffLog l) (mord p (n i)) (S.a i j) (S.b i k)

theorem multiply_a (h : M.points = 0) (i j) :
    mord p (n i) • (S.a i j).1 = 0 := by
  rw [S.a_eq,M.smul_endpoint (mord_pos ..).ne',h,LinearMap.zero_apply,map_zero]

theorem multiply_b (h : M.points = 0) (i k) :
    mord p (n i) • (S.b i k).1 = 0 := by
  rw [S.b_eq,M.smul_endpoint (mord_pos ..).ne',h,LinearMap.zero_apply,map_zero]

theorem weights_clear [G.Separated] [O.Background]
    (hs : B.ScalarLaws) (hs0 : 0 ∈ s) (h : M.points = 0) (l : Module.Dual ℚ G.Lie) :
    O.AClear (fun r => B.act.arith (unc (S.weights D l) r)) :=
  D.z_clear _ hs hs0 _ _ _ (fun _ => S.multiply_a h ..) (fun _ => S.multiply_b h ..)


private def pack (x : OnPairs P (D.Z →ₐ[ℚ] Formal)) : D.Z →ₐ[ℚ] OnPairs P Formal :=
  AlgHom.pi (fun i => AlgHom.pi (fun j => AlgHom.pi (x i j)))

omit [G.IsSplitSemiAV] in
private theorem combine (x y : OnPairs P (D.Z →ₐ[ℚ] Formal)) (b) :
    twin (pack D x) (pack D y) b = fun i j k => twin (x i j k) (y i j k) b := by
  induction b using _root_.TensorProduct.inductionOn with
  | add a b ia ib => simp only [map_add,ia,ib]; rfl
  | tmul a b => simp only [twin_pure]; rfl

variable (P) in
private def nils : Ideal (OnPairs P Formal) where
  carrier := {z | ∀ i j k, Formal.res (z i j k) = 0}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := fun hx hy i j k => by simp [hx i j k,hy i j k]
  smul_mem' := fun _ _ hx i j k => by simp [hx i j k]

omit [G.IsSplitSemiAV] in
private theorem nils_sq : (nils P)^2 = ⊥ := by
  rw [sq,←le_bot_iff,Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  funext i j k
  exact Formal.square_zero (hx i j k) (hy i j k)


variable [G.Separated] [O.Background] [O.Complete] {v : M.shape → ℤ} {d k : ℕ}

theorem weights_echo (hp : OnChunk M.labelRules v d k n P)
    (hs : B.ScalarLaws) {e} (he : B.Separates e) (h : M.points = 0)
    (l : Module.Dual ℚ G.Lie) :
    Echoes n P (q M l) (S.weights D l) := by
  let f : OnPairs P _ := fun i j _ => D.plain (S.a i j)
  let g : OnPairs P _ := fun i _ k => D.plain (S.b i k)
  let f' : OnPairs P _ := fun i j _ => D.hat (S.a i j)
  let g' : OnPairs P _ := fun i _ k => D.hat (S.b i k)
  have hfg (b) : twin (pack D f) (pack D g) b =
      fun i j k => Formal.canon (S.val D b i j k) := by
    rw [combine]
    funext i j k
    rw [val, Stage.pair, ← AlgHom.comp_apply, comp_twin]; rfl
  have ht := D.taylor (diffLog l) (pack D f) (pack D g) (pack D f') (pack D g')
    (errors n P) _ nils_sq (fun a _ _ _ => D.van_hat _ a) (fun a _ _ _ => D.van_hat _ a)
    (by
      intro b hb a
      rw [hfg]
      exact hp.error_left hs he _ (S.shortVanishing D hp b hb)
        (fun i j => D.hat (S.a i j) a - D.plain (S.a i j) a) ((D.delta hs a).reindex _))
    (by
      intro b hb a
      rw [hfg]
      exact hp.error_right hs he _ (S.shortVanishing D hp b hb)
        (fun i k => D.hat (S.b i k) a - D.plain (S.b i k) a) ((D.delta hs a).reindex _))
  rw [hfg,combine,combine,combine] at ht
  apply hp.echoes hs _ _ (S.fits D hp l)
  apply Set.mem_of_eq_of_mem _ (errors_mord ht)
  funext i j k'
  simp only [weights,Stage.z,Pi.smul_apply,Pi.sub_apply, map_nsmul, smul_sub]
  rw [D.bill_eq _ _ _ (S.multiply_b h i k'), D.bill_eq _ _ _ (S.multiply_a h i j)]


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Disp.Stops
