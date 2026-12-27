module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Fock.Shear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal.Pair

/-!
# Sweep submodularity

For any nonempty `J ⊆ A ∩ B`, `phi_submod` bounds `Φ(A ∪ B) + Φ(J)` by
`Φ(A) + Φ(B)`. Compare union sweep and overlap sweep using the exterior diagonal
shear on doubled modes. Expose big sums at overlap ports, paying ordinary width
overhead only for the few possible degree splittings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
open BSD.H BSD.Flat _root_.Filter Filter
open Real (log)

private theorem expose {H : TF Point ℚ} (tr : H.Triv)
    {b c : Box Point} [Fintype c.I] (v : (b.prod c).I → ℚ) :
    H (b.tensor fun i => ∑ j, v (i,j)) ≤ H ((b.prod c).tensor v) := by
  classical
  apply tr.monotone
  refine ⟨Ker.delta ℚ (fun i => i.1) (fun _ _ _ h => h.1),?_⟩
  funext i
  unfold Ker.act
  let := Fintype.ofFinite b.I
  simp only [Ker.delta_val,Box.tensor]
  change ∑ᶠ x : b.I × c.I, v x * _ = _
  rw [finsum_eq_sum_of_fintype,Fintype.sum_prod_type]
  simp

namespace Fock
variable (F : Fock)

/-- Trace after insertion of diagonal shear. -/
def bend (u : F.M) (e : ℕ) (v : F.M) (d : ℕ) (w : F.M) :=
  (F.pair F).τ (F.L F u * F.R F e v * F.D d w)

/-- Induction predicate: upper bound c after adding weights. -/
def Rake (H : TF Point ℚ) (S A B J : Finset Point) (c : ℝ) : Prop :=
  ∀ ⦃b : Box Point⦄, b.On S → ∀ {u v w a e d x y z},
    Sweep F b A u a x → Sweep F b B v e y → Sweep F b J w d z →
    a + e + d = 2*F.n →
    H (b.tensor fun i => F.bend (u i) e (v i) d (w i)) ≤ ↑(c-(x+y+z))

variable {F} {H : TF Point ℚ} {S A B J : Finset Point}

private theorem bend_base (u e v) (q : ℚ) :
    F.bend u e v 0 (q • 1) = F.τ (q • u) * F.τ v := by
  simp [bend,τ_lr]
  ring

private theorem bend_expand {e d k : ℕ} (u v w w' : F.M) (gv : F.Gr e v)
    {L : Type} [Fintype L] (X Y : Fin (d+1) → L → F.M)
    (gx : ∀ a i, F.Gr a.val (X a i))
    (h : F.D d w = ∑ a, ∑ i, F.L F (X a i) * F.R F (d-a.val) (Y a i)) :
    F.bend u e v (d+k) (w*w') =
      ∑ a, ∑ i, F.bend (((-1:ℚ)^(e*a.val)) • (u * X a i))
        (e + (d-a.val)) (v * Y a i) k w' := by
  unfold bend
  rw [D_mul,h]
  simp only [Finset.sum_mul,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [map_smul,L_mul,R_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (F.R F e v), (gv.right F).super ((gx a i).left F)]
  simp [mul_assoc]

private theorem Full.local_split (full : F.Full)
    {b : Box Point} {p : Point} {d : ℕ} {w : b.I → F.M}
    (lw : b.fmt.Local p w) (gw : ∀ i, F.Gr d (w i)) :
    ∃ X Y : b.I → Fin (d+1) → F.X × F.X → F.M,
      b.fmt.Local p X ∧ b.fmt.Local p Y ∧
      (∀ i a j, F.Gr a.val (X i a j)) ∧ (∀ i a j, F.Gr (d-a.val) (Y i a j)) ∧
      (∀ i, F.D d (w i) = ∑ a, ∑ j,
        F.L F (X i a j) * F.R F (d-a.val) (Y i a j)) := by
  choose X Y x y h using (fun z : {m // F.Gr d m} => full.split full _ z.property.D)
  let f := fun i => (⟨w i,gw i⟩ : {m // F.Gr d m})
  have lf : b.fmt.Local p f := fun _ _ eq => Subtype.ext (lw eq)
  exact ⟨fun i => X (f i),fun i => Y (f i),
    fun _ _ e => congrArg _ (lf e),fun _ _ e => congrArg _ (lf e),
    fun i => x (f i),fun i => y (f i),fun i => h (f i)⟩

/-- Peel a port of J. -/
theorem Rake.insert (full : F.Full) (tr : H.Triv)
    {c} (h : F.Rake H S A B J c) {p} (pa : p ∈ A) (pb : p ∈ B) (ps : p ∈ S) :
    F.Rake H S A B (insert p J) (c + H.width S * log (2*F.n+1)) := by
  intro b hon u v w₀ a e d₀ x y z₀ su sv sw₀ deg
  rw [Finset.insert_eq] at sw₀
  obtain ⟨w,d,z,w',k,z',sw,sw',eq,rfl,rfl⟩ := sw₀.split
  obtain ⟨rfl,lw⟩ := sw.of_single
  obtain ⟨X,Y,lx,ly,gx,gy,ex⟩ := full.local_split lw sw.grade
  let leg := Box.leg p (F.X × F.X)
  let term (j : Fin (d+1)) (i : b.I) (r : F.X × F.X) :=
    F.bend (((-1:ℚ)^(e*j.val)) • (u i * X i j r)) (e + (d-j.val)) (v i * Y i j r) k (w' i)
  let part := fun j i => ∑ r, term j i r
  have small (j : Fin (d+1)) :
      H (b.tensor (part j)) ≤ ↑(c-(x+y+(d*p.2+z'))) := by
    let : Fintype leg.I := inferInstanceAs (Fintype (F.X × F.X))
    refine (expose (b:=b) (c:=leg) tr (fun i => term j i.1 i.2)).trans ?_
    have sx : Sweep F (b.prod leg) A (fun i => X i.1 j i.2) j.val (j.val*p.2) :=
      .port pa (fun _ _ e => by rw [lx e.1,e.2 rfl]) fun _ => gx ..
    have sy : Sweep F (b.prod leg) B (fun i => Y i.1 j i.2) (d-j.val) ((d-j.val : ℕ)*p.2) :=
      .port pb (fun _ _ e => by rw [ly e.1,e.2 rfl]) fun _ => gy ..
    refine (h (Box.On.prod hon (Format.leg_on ps _))
      (((su.fst leg).mul sx).scale _) ((sv.fst leg).mul sy) (sw'.fst leg)
      (by omega)).trans (le_of_eq ?_)
    rw [Nat.cast_sub (by omega)]
    congr 1; ring
  have body : (fun i => F.bend (u i) e (v i) (d+k) (w₀ i)) = ∑ᶠ j, part j := by
    funext i
    rw [eq,finsum_eq_sum_of_fintype,Finset.sum_apply]
    exact bend_expand _ _ _ _ (sv.grade i) _ _ (gx i) (ex i)
  rw [body]
  apply (H.finsum_le hon part small).trans
  rw [← WithBot.coe_add,WithBot.coe_le_coe,Nat.card_eq_fintype_card,Fintype.card_fin]
  have : log ↑(d+1) ≤ log (2*F.n+1) := Real.log_le_log (by positivity)
    (by exact_mod_cast (show d+1 ≤ 2*F.n+1 by omega))
  linarith [mul_le_mul_of_nonneg_left this (H.width_nonneg S)]

end Fock

namespace Arena
variable (T : Arena)

private theorem rake_base (S A B) (h) {r : ℝ} (hr : 0 < r) :
    (T.sys h).Rake (T.price hr) S A B ∅ ((T.sys h).n * (T.phi A + T.phi B)) := by
  intro b _ u v w a e d x y z su sv sw deg
  obtain ⟨rfl,rfl,q,g⟩ := sw.of_empty
  simp only [g,Fock.bend_base]
  let X := b.tensor fun i => (T.sys h).τ (q • u i)
  let Y := b.tensor fun i => (T.sys h).τ (v i)
  apply le_trans ((T.price hr).read_le (b:=b) (c:=(X*Y).toBox)
    (X*Y).val (fun i => (i,i)) (fun _ _ _ e => ⟨e,e⟩))
  change T.price hr (X*Y) ≤ _
  rw [TF.mul]
  refine (add_le_add ((T.bound_phi A).le (su.scale q) hr)
    ((T.bound_phi B).le sv hr)).trans (le_of_eq ?_)
  rw [← WithBot.coe_add]
  congr 1; ring

private theorem rake {S A B J} (ja : J ⊆ A) (jb : J ⊆ B) (js : J ⊆ S)
    (h) {r : ℝ} (hr : 0 < r) :
    (T.sys h).Rake (T.price hr) S A B J
      (J.card * (T.price hr).width S * log (2 * (T.sys h).n+1) +
        (T.sys h).n * (T.phi A + T.phi B)) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul,zero_add]
    exact T.rake_base S A B h hr
  | @insert p J hp ih =>
    simp only [Finset.insert_subset_iff] at ja jb js
    rw [Finset.card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_mul,
      add_right_comm]
    exact (ih ja.2 jb.2 js.2).insert (T.sys_full _) (T.price_triv hr) ja.1 jb.1 js.1

variable {A B J : Finset Point}

private theorem rake_tests {S} (ja : J ⊆ A) (jb : J ⊆ B) (js : J ⊆ S)
    {h} {r : ℝ} (hr : 0 < r) (x : T.Test (A ∪ B) h) (y : T.Test J h)
    (xs : x.b.On S) (ys : y.b.On S) :
    (T.sys h).n * (x.value hr + y.value hr) ≤
      J.card * (T.price hr).width S * log (2 * (T.sys h).n+1) +
        (T.sys h).n * (T.phi A + T.phi B) := by
  obtain ⟨u,a,s,v,e,t,su,sv,eq,n,w⟩ := x.swept.split
  have hxy :
      ((x.b.prod y.b).tensor fun i =>
        (T.sys h).bend (u i.1) e (v i.1) (T.sys h).n (y.u i.2)) =
        x.tensor * y.tensor := by
    apply congrArg (x.b.prod y.b).tensor
    funext i
    change _ = (T.sys h).τ (x.u i.1) * _
    rw [eq]
    exact Fock.τ_shear_rule (su.grade _) (sv.grade _) (y.swept.grade _)
  have nz : x.tensor.NZ := x.nz
  have nz' : y.tensor.NZ := y.nz
  have l := T.rake ja jb js h hr (Box.On.prod xs ys) (su.fst _) (sv.fst _)
    (y.swept.snd _) (by omega)
  rw [hxy,TF.mul,← (T.price hr).coe_real nz,← (T.price hr).coe_real nz',
    ← WithBot.coe_add,WithBot.coe_le_coe,le_sub_iff_add_le] at l
  rwa [Test.value,Test.value,← add_div,mul_div_cancel₀ _ (T.sys_pos _).ne',
    add_add_add_comm,w]

private theorem rake_limit (ja : J ⊆ A) (jb : J ⊆ B)
    {h k} (x : T.Test (A ∪ B) h) (y : T.Test J k)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    x.value hr + y.value hs ≤ T.phi A + T.phi B := by
  let S := J ∪ x.b.support ∪ y.b.support
  have js : J ⊆ S := fun i hi => by simp [S,hi]
  have hm : 0 < max r s := hr.trans_le (le_max_left ..)
  refine (add_le_add (x.mono hr hm (le_max_left ..)) (y.mono hs hm (le_max_right ..))).trans ?_
  apply T.pass (by norm_num : (0 : ℝ) < 2) 1 (J.card * (T.price hm).width S)
  filter_upwards [eventually_ge_atTop h,eventually_ge_atTop k] with l hl kl
  obtain ⟨u,us,eu⟩ := x.raise S (x.b.on_iff.mpr fun i hi => by simp [S,hi]) hm hl
  obtain ⟨v,vs,ev⟩ := y.raise S (y.b.on_iff.mpr fun i hi => by simp [S,hi]) hm kl
  rw [← eu,← ev]
  exact T.rake_tests ja jb js hm u v us vs

/-- Submodularity (with any nonempty subset of the intersection). -/
theorem phi_submod (ja : J ⊆ A) (jb : J ⊆ B) (jne : J.Nonempty) :
    T.phi (A ∪ B) + T.phi J ≤ T.phi A + T.phi B := by
  have ne : (A ∪ B).Nonempty := (jne.mono ja).mono Finset.subset_union_left
  rw [← le_sub_iff_add_le]
  apply T.phi_le ne
  intro h x r hr
  rw [le_sub_comm]
  apply T.phi_le jne
  intro k y s hs
  rw [le_sub_iff_add_le']
  exact T.rake_limit ja jb x y hr hs

end Arena
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Thermal
