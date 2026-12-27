module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Projects.Holonomy

/-!
# Graph classes and motions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open ProbeField

namespace Projects

variable {q : Nat.Primes} {L : Type} [CommRing L] [Algebra ℂ L]
  {s : L} {p : Projects s} {i j : Spot q}
  {K K' : Subfield (ProbeField q)} {h g : Move q}

variable {m : ℕ}

namespace Rooted

variable (R : p.Rooted q m) (M : p.Motion q)

def actFamily : p.Family q :=
  fun _ P => M.lift (R.u _ (M.back (M.turn_iff.mpr rfl) P))

private lemma act_apply (e : j.turn M.σ = i) (P : p.Point i) :
    R.actFamily M i P = M.lift (R.u _ (M.back e P)) := by
  obtain rfl := M.turn_iff.mp e
  rfl

def act : p.Rooted q m where
  cls := Kum.map M.op R.cls
  a := M.op R.a
  rep := R.rep.map _
  u := R.actFamily M
  good := by
    intro h hh _ _ P Q c
    have l := M.sweeps.firmG
    have r : Firm (G q) (M.push h) := (l.inv.mul (c.firm hh)).mul l
    unfold actFamily
    rw [← M.square,R.good _ r.steady _ _ (M.push_carries _ (M.turn_iff.mpr rfl) c)]
  pow P := by rw [actFamily,← map_pow,R.pow,M.back_lift]
  ne P := (map_ne_zero M.lift).mpr (R.ne _)

lemma act_cls : (R.act M).cls = Kum.map M.op R.cls := rfl

lemma act_pay (e : j.turn M.σ = i) (P Q : p.Point i) :
    (R.act M).pay h P Q =
      M.lift (R.pay (M.push h) (M.back e P) (M.back e Q)) := by
  unfold pay
  simp only [act,R.act_apply M e]
  rw [map_div₀,M.square]

variable {R} {P Q : p.Point i}

lemma act_branch (t : R.Tuned) (hm : 0 < m)
    (hh : Fixes (E q) h) (c : Carries h P Q) (b : Branch P Q) :
    (R.act M).pay h P Q = 1 := by
  have e := (M.turn_iff (i := i)).mpr rfl
  rw [R.act_pay M e, t.branch hm (M.push_fixes M.sweeps.runs.firmE hh)
    (M.push_carries e e c) ((M.branch e).mpr b),map_one]

lemma torsion_lift {d : ℕ} (hm : 0 < m)
    (hd : ∀ z : Cp q, z^m = 1 → M.σ • z = z^d)
    {z : ProbeField q} (hz : z^m = 1) :
    M.lift z = z^d := by
  obtain ⟨a,rfl⟩ := torsion_cp hm hz
  have ha : a^m = 1 := (algebraMap _ (ProbeField q)).injective (by rw [map_pow,map_one,hz])
  rw [M.sweeps.runs.cp,hd a ha,map_pow]

lemma locked (t : R.Tuned) (lock : M.Locks) (hm : 0 < m) (d : ℕ)
    (hd : ∀ z : Cp q, z^m = 1 → M.σ • z = z^d) :
    Kum.map M.op R.cls = d • R.cls := by
  rw [← act_cls]; refine (R.act M).compare R hm d ?_
  intro i g hg P Q c
  by_cases b : Branch P Q
  · rw [act_branch M t hm hg c b,t.branch hm hg c b,one_pow]
  have l : Cluster P Q := ⟨_,hg,c⟩
  obtain ⟨e,bp⟩ := lock i _ _ l b
  obtain ⟨_,bq⟩ := lock i _ _ l.symm (fun br => b br.symm)
  rw [R.act_pay M e, ← t.parallel hm hg c (M.push_fixes M.sweeps.runs.firmE hg)
    (M.push_carries e e c) bp bq]
  exact torsion_lift M hm hd (R.pay_pow c)

lemma inertia_lift (hm : ¬ q.val ∣ m) (hi : M.σ ∈ Iq q)
    {z : ProbeField q} (hz : z^m = 1) : M.lift z = z := by
  refine (torsion_lift M (prime_pos hm) ?_ hz).trans (pow_one _)
  intro x hx
  rw [pow_one]
  have xn : ‖x‖ = 1 := by
    apply pow_left_inj₀ (norm_nonneg _) zero_le_one (prime_pos hm).ne' |>.mp
    rw [← norm_pow,hx,norm_one,one_pow]
  have r := red_self xn.le
  have r' := r.gq M.σ
  rw [kq.smul_Iq hi] at r'
  exact r'.root_unique r (red_ne.mpr xn)
    (mt (CharP.cast_eq_zero_iff _ q.val m).mp hm) (by rw [← smul_pow',hx,smul_one])

lemma same_act_pay (N : p.Motion q) (t : R.Tuned)
    (two : p.Two q) (flex : p.Flex q) (hm : ¬ q.val ∣ m)
    (mi : M.σ ∈ Iq q) (ni : N.σ ∈ Iq q)
    (hh : Fixes (E q) h) (c : Carries h P Q) (prox : P.vert.Prox M.op N.op) :
    (R.act M).pay h P Q = (R.act N).pay h P Q := by
  have mp := prime_pos hm
  by_cases b : Branch P Q
  · rw [act_branch _ t mp hh c b,act_branch _ t mp hh c b]
  have l : Cluster P Q := ⟨_,hh,c⟩
  have e := M.inertiaEdge i mi
  have d := N.inertiaEdge i ni
  have bp := flex M N mi ni i P prox
  have bq := two.other ((M.cluster e).mpr l) ((N.cluster d).mpr l)
    ((M.branch e).not.mpr b) ((N.branch d).not.mpr b) bp
  have cm := M.push_carries e e c
  have cn := N.push_carries d d c
  rw [R.act_pay M e,R.act_pay N d,inertia_lift M hm mi (R.pay_pow cm),
    inertia_lift N hm ni (R.pay_pow cn)]
  exact t.parallel mp (M.push_fixes M.sweeps.runs.firmE hh) cm
    (N.push_fixes N.sweeps.runs.firmE hh) cn bp bq

variable {ι : Type} [Fintype ι]

private lemma cancel {A B' : Type} [AddCommGroup A] [CommMonoid B']
    (x : ι → A) (r : ι → ι → Prop)
    (h : ∀ w : ι → ℤ, (∀ j k, r j k → w j = w k) → (∑ j, w j • x j) = 0)
    (f : ι → ι → B') (same : ∀ j k, r j k → f j = f k)
    (kill : ∀ t : Finset ι, (∑ j ∈ t, x j) = 0 → ∀ i, (∏ j ∈ t, f i j) = 1) :
    (∏ i, f i i) = 1 := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := f) (fun _ hi => Finset.mem_image_of_mem _ hi)]
  apply Finset.prod_eq_one
  intro g hg
  obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hg
  have ht := h (fun j => if f j = f i then 1 else 0) (fun j k e => by rw [same _ _ e])
  simp only [ite_smul,one_smul,zero_smul,← Finset.sum_filter] at ht
  rw [← kill _ ht i]
  exact Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]

lemma row (hm : ¬ q.val ∣ m)
    {outer : Widget q L → Prop} (guard : p.Guard outer)
    (two : p.Two q) (flex : p.Flex q)
    (M : ι → p.Motion q) (hi : ∀ j, (M j).σ ∈ Iq q)
    (R : ι → p.Rooted q m) (t : ∀ j, (R j).Tuned)
    (row : ∀ v, v.Gauss s → outer v →
      v.Row (fun j => (M j).op) (fun j => (R j).cls)) :
    ∑ j, Kum.map (M j).op (R j).cls = 0 := by
  have mp := prime_pos hm
  obtain ⟨S,eq,kill⟩ := simultaneous mp R
  have ts (j) : (S j).Tuned := by
    have w : (R j).cls.Rep (S j).a := eq j ▸ (S j).rep
    exact fun i P => (t j i P).rep (R j).rep w
  simp_rw [← eq]
  let A := prod Finset.univ (fun j => (S j).act (M j))
  change A.cls = 0
  have one i h (hh : Fixes (E q) h) (P Q : p.Point i) (c : Carries h P Q)
      (ho : outer P.vert) : A.pay h P Q = 1 := by
    unfold A; rw [prod_pay]
    refine cancel _ _ (row _ P.gauss_s ho)
      (fun j k => ((S k).act (M j)).pay h P Q)
      (fun _ _ e => funext fun _ => same_act_pay _ _ (ts _) two flex hm
        (hi _) (hi _) hh c e) ?_
    intro U rel j
    have e := (M j).inertiaEdge i (hi j)
    simp_rw [act_pay _ _ e]
    rw [← map_prod, kill U rel _ _ _ _ ((M j).push_carries e e c), map_one]
  refine A.detect mp (fun i h hh P Q c => ?_)
  by_cases b : Branch P Q
  · unfold A; rw [prod_pay]
    exact Finset.prod_eq_one (fun j _ => act_branch _ (ts j) mp hh c b)
  rcases guard i P Q ⟨_,hh,c⟩ b with p | q
  · exact one _ _ hh _ _ c p
  · exact inv_eq_one.mp ((A.pay_inv mp c).symm.trans (one _ _ hh.inv _ _ c.inv q))

end Rooted
end Projects
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
