module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Msg.Bind

/-!
# Projection argument: tape formalism

An additive scalar slot at each window [a, t), with truncations
and tail inclusions. A record is *attainable* if realized by an
arithmetic section map (i.e. integral); this will be an additive
subgroup of slot-valued row functionals, stable under truncations
and tail inclusions, also able to retract a tail.

`Loops` is the main hypothesis: at any pivot `a`, through any
length `r ≥ 1`, we can implement the return matrix on each lane,
on attainable records in the right domain. However:

* We must supply a longer input slot and allow the output slot to
  start earlier.
* Return scaled by a nonzero integer.

Moreover loops are "contracting" in the sense of a depth estimate
(through *any* length supported by the output), and so one can
iterate into long slots, even with the losses.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix

namespace BSD.P4.Fax.Msg.Bind

universe u

variable {m : Msg} {ℓ : Nat.Primes} (b : m.Bind ℓ)

structure Tape (b : m.Bind ℓ) where
  X : ℝ → ℝ → Type u
  [grp (a t : ℝ) : AddCommGroup (X a t)]
  put {a c s t} : c ≤ a → s ≤ t → (X a t →+ X c s)
  put_put {a c d t s j} (k : d ≤ c) (k' : j ≤ s) (h : c ≤ a) (h' : s ≤ t) (x) :
    put k k' (put h h' x) = put (k.trans h) (k'.trans h') x
  put_id {a t} (x : X a t) : put le_rfl le_rfl x = x
  inj {a c t} (h : c ≤ a) : Function.Injective (put (t := t) h le_rfl)

  muted {a t} : t ≤ a → ∀ x : X a t, x = 0
  can {a t} : AddSubgroup (m.Ch ℓ →+ X a t)
  put_mem {a c s t} (h : c ≤ a) (k : s ≤ t) {f : m.Ch ℓ →+ X a t} :
    f ∈ can → (put h k).comp f ∈ can
  retract {a c t} (h : c ≤ a) (k : a ≤ t) {f : m.Ch ℓ →+ X c t} :
    f ∈ can → (∀ r, put le_rfl k (f r) = 0) →
    ∃ g ∈ can, (put h le_rfl).comp g = f

attribute [instance] Tape.grp
attribute [simp] Tape.put_id

variable {b}

def Lane.Dom {X : Type*} [AddCommGroup X] (L : b.Lane) (f : m.Ch ℓ →+ X) : Prop :=
  ∀ r : m.Ch ℓ, r * L.P = 0 → f r = 0

namespace Tape

variable (T : b.Tape)

abbrev Rec (a t) := m.Ch ℓ →+ T.X a t


/-- Behavior of one loop at pivot `a`, reading through length `L`.
Input endpoint `K` to output endpoint `J`. Depth uses cost `C`. -/
structure Spec (L C : ℝ) {a c J K} (h : c ≤ a) (j : J ≤ K) (w : ℤ)
    (f : T.Rec a K) (g : T.Rec c J) : Prop where
  domain (B : b.Lane) : B.Dom f → B.Dom g
  short (B : b.Lane) : B.Dom f → ∀ {u} (p : u ≤ J), a ≤ u → u ≤ a + L →
    ∀ r, B.ok r → T.put le_rfl p (g r) = w • T.put h (p.trans j) (f (r * b.turn))
  depth (B : b.Lane) : B.Dom f → ∀ {u v} (p : u ≤ J) (q : v ≤ K),
    a ≤ u → C + (u-a)/2 ≤ v-a →
    (∀ r, B.ok r → T.put le_rfl q (f r) = 0) →
    ∀ r, B.ok r → T.put le_rfl p (g r) = 0

def Runs (L C : ℝ) : Prop :=
  ∀ (a J K : ℝ) (j : J ≤ K), a + L ≤ J → C + (J-a)/2 ≤ K-a →
    ∃ (c : ℝ) (h : c ≤ a) (w : ℤ), w ≠ 0 ∧
      ∀ f : T.Rec a K, f ∈ T.can → ∃ g ∈ T.can, T.Spec L C h j w f g

def Loops : Prop := ∀ L, 1 ≤ L → ∃ C, 0 ≤ C ∧ T.Runs L C


/-- Target through D.
Input guarantees an initializing procedure: lift (up to scaling)
at arbitrary precision, correct through D after applying the projector. -/
structure Target {D} (x : T.Rec 0 D) : Prop where
  init (K : ℝ) (p : D ≤ K) : ∃ f : T.Rec 0 K, f ∈ T.can ∧ ∃ z : ℤ, z ≠ 0 ∧
    ∀ r, T.put le_rfl p (f (r * b.U)) = z • x r

variable {T} {L C a c t : ℝ}

lemma Runs.same (runs : T.Runs L C)
    {J} (e : a + L ≤ J) (cost : C + (J-a)/2 ≤ J-a)
    (hL : 0 ≤ L)
    (B : b.Lane) (all : ∀ r, B.ok r) :
    ∃ w : ℤ, w ≠ 0 ∧ ∀ f : T.Rec a J, f ∈ T.can → B.Dom f →
      ∃ g ∈ T.can, T.Spec L C le_rfl le_rfl w f g := by
  obtain ⟨c,h,w,n,go⟩ := runs a J J le_rfl e cost
  refine ⟨w,n,fun f hf dom => ?_⟩
  obtain ⟨g,hg,s⟩ := go f hf
  have k : a ≤ J := by linarith
  have z r : T.put le_rfl k (g r) = 0 := by
    rw [s.short B dom k le_rfl (by linarith) _ (all _),
      ← T.put_put h le_rfl le_rfl k, T.muted le_rfl (T.put le_rfl k _),map_zero,smul_zero]

  obtain ⟨y,hy,eq⟩ := T.retract h k hg z
  have eq' (r) : T.put h le_rfl (y r) = g r := DFunLike.congr_fun eq r
  refine ⟨y,hy,⟨?_,?_,?_⟩⟩
  · intro A d r ann
    apply T.inj h
    rw [eq', s.domain A d r ann,map_zero]
  · intro A d u p ua ul r hr
    apply T.inj h
    rw [map_zsmul, T.put_put,T.put_put,
      ← T.put_put le_rfl p h le_rfl,eq',s.short A d p ua ul r hr]
  · intro A d u v p q ua uv van r hr
    apply T.inj h
    rw [map_zero, T.put_put, ← T.put_put le_rfl p h le_rfl,eq']
    exact s.depth A d p q ua uv van r hr


end Tape

lemma Lane.dom_all {X : Type*} [AddCommGroup X] (B : b.Lane) (h : B.P = 1)
    (f : m.Ch ℓ →+ X) : B.Dom f := by
  intro r hr
  rw [h,Matrix.mul_one] at hr
  rw [hr,map_zero]

lemma Lane.Dom.project {X : Type*} [AddCommGroup X] {B : b.Lane}
    {f : m.Ch ℓ →+ X} (h : B.Dom f) (r) : f (r * B.P) = f r := by
  rw [← sub_eq_zero, ← map_sub]
  exact h _ (by rw [Matrix.sub_mul, Matrix.mul_assoc,B.idem,sub_self])

namespace Tape

variable {T : b.Tape} {D : ℝ} {x : T.Rec 0 D}

lemma flat (loops : T.Loops) (F : b.Flat) (d : 1 ≤ D) (target : T.Target x) :
    ∃ z : ℤ, z ≠ 0 ∧ z • x ∈ T.can := by
  obtain ⟨C,cost,runs⟩ := loops D d
  obtain ⟨J,p,large⟩ : ∃ J, D ≤ J ∧ C + (J-0)/2 ≤ J-0 := ⟨D+2*C,by linarith,by linarith⟩
  obtain ⟨w,wn,go⟩ := runs.same (by linarith) large (by linarith) F.full (fun _ => trivial)
  obtain ⟨f,hf,z,zn,init⟩ := target.init J p

  have it (i : ℕ) : ∃ g : T.Rec 0 J, g ∈ T.can ∧ ∀ r,
      T.put le_rfl p (g r) = w^i • T.put le_rfl p (f (r * b.turn ^ i)) := by
    induction i with
    | zero => exact ⟨f,hf,fun r => by simp⟩
    | succ i ih =>
      obtain ⟨g,hg,eq⟩ := ih
      have dom := F.full.dom_all rfl g
      obtain ⟨y,hy,s⟩ := go g hg dom
      refine ⟨y,hy,fun r => ?_⟩
      rw [s.short F.full dom p (by linarith) (by linarith) r trivial,
        eq, Matrix.mul_assoc,pow_succ',pow_succ',mul_smul]
  choose g hg eq using it
  obtain ⟨N,c,v,vn,proj⟩ := F.projector
  refine ⟨w^N * v * z,mul_ne_zero (mul_ne_zero (pow_ne_zero _ wn) vn) zn,?_⟩

  suffices (w^N * v * z) • x =
      ∑ i ∈ Finset.range N, c i • w^(N-i) • ((T.put le_rfl p).comp (g i)) by
    rw [this]
    exact sum_mem fun i _ => zsmul_mem (zsmul_mem (T.put_mem le_rfl p (hg i)) _) _
  apply DFunLike.ext; intro r
  rw [AddMonoidHom.smul_apply,mul_smul, ← init,mul_smul,
    ← map_zsmul, ← map_zsmul f, ← Matrix.mul_smul, ← proj,
    Matrix.mul_sum,map_sum,map_sum,Finset.smul_sum,AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Matrix.mul_smul,map_zsmul,map_zsmul,
    AddMonoidHom.smul_apply,AddMonoidHom.smul_apply,AddMonoidHom.comp_apply,
    eq, ← mul_smul (w^(N-i)), ← pow_add,
    Nat.sub_add_cancel (Finset.mem_range.mp hi).le,smul_comm]


/-- At pivot `a`: an attainable low record whose unit component is
already correct through D, up to a nonzero scaling. -/
def At (F : b.Fold) (x : T.Rec 0 D) {J a : ℝ} (p : D ≤ J) (h : a ≤ 0) : Prop :=
  ∃ f : T.Rec a J, f ∈ T.can ∧ F.low.Dom f ∧ ∃ z : ℤ, z ≠ 0 ∧
    ∀ r, T.put le_rfl p (f (r * b.U)) = z • T.put h le_rfl (x r)

variable {F : b.Fold} {L C J a : ℝ} {p : D ≤ J} {h : a ≤ 0}

lemma At.earlier (e : At F x p h) {t} (k : t ≤ a) :
    At F x p (k.trans h) := by
  obtain ⟨f,hf,dom,z,n,s⟩ := e
  refine ⟨_, T.put_mem k le_rfl hf, ?_,z,n,fun r => ?_⟩
  · intro r hr
    rw [AddMonoidHom.comp_apply,dom r hr,map_zero]
  · rw [AddMonoidHom.comp_apply,T.put_put,
      ← T.put_put k le_rfl le_rfl p,s,map_zsmul,T.put_put]


lemma start (loops : T.Loops) (F : b.Fold) (d : 1 ≤ D) (target : T.Target x)
    (p : D ≤ J) : ∃ (a : ℝ) (h : a ≤ 0), At F x p h := by
  obtain ⟨C,cost,runs⟩ := loops J (d.trans p)
  obtain ⟨K,j,e⟩ : ∃ K, J ≤ K ∧ C + (J-0)/2 ≤ K-0 := ⟨J+C,by linarith,by linarith⟩
  obtain ⟨a,h,w,wn,go⟩ := runs 0 J K j (by linarith) e
  obtain ⟨f,hf,z,zn,init⟩ := target.init K (p.trans j)
  obtain ⟨g,hg,s⟩ := go f hf
  obtain ⟨n,d',ne,eigen⟩ := F.top_eigen
  refine ⟨a,h,_, sub_mem (zsmul_mem hg d') (zsmul_mem
    (zsmul_mem (T.put_mem h j hf) n) w), ?_, w*((d'-n)*z),
    mul_ne_zero wn (mul_ne_zero ne zn), fun r => ?_⟩
  · intro r hr
    have e := s.short F.top (F.top.dom_all rfl f) le_rfl
      (by linarith) (by linarith) r hr
    rw [T.put_id] at e
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.comp_apply]
    rw [e, smul_comm d', ← map_zsmul, ← map_zsmul f,eigen r hr,map_zsmul,map_zsmul,sub_self]

  · simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.comp_apply,
      map_sub,map_zsmul,T.put_put]
    rw [s.short b.mono (b.mono.dom_all rfl f) p (by linarith) (by linarith) _ (b.mono_ok r),
      Matrix.mul_assoc,b.U_run,
      ← T.put_put h le_rfl le_rfl (p.trans j),init,map_zsmul,
      smul_comm d',mul_smul,mul_smul,sub_smul,smul_sub]

def reduce (F : b.Fold) (w : ℤ) (f g : T.Rec a J) : T.Rec a J :=
  F.d • g - w • F.n • f

lemma Spec.reduce {f g : T.Rec a J} {w} (s : T.Spec L C le_rfl le_rfl w f g)
    (dom : F.low.Dom f) {u} (p : u ≤ J) (ua : a ≤ u) (ul : u ≤ a + L) (r) :
    T.put le_rfl p ((Tape.reduce F w f g) r) =
      w • (F.d-F.n) • T.put le_rfl p (f (r * b.U)) := by
  have e : f (r * (F.d • b.turn - F.n • (1 : m.Sq ℓ))) = (F.d-F.n) • f (r * b.U) := by
    conv_lhs => rw [← dom.project]
    erw [Matrix.mul_assoc,F.low_eq,Matrix.mul_smul,map_zsmul,
      ← Matrix.mul_assoc,dom.project]
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,map_sub,map_zsmul] at e
  simp only [Tape.reduce,AddMonoidHom.sub_apply,AddMonoidHom.smul_apply,map_sub,map_zsmul]
  rw [s.short F.low dom p ua ul r trivial, smul_comm F.d, ← smul_sub,
    ← map_zsmul, ← map_zsmul (T.put le_rfl p), ← map_sub,e,map_zsmul]


lemma put_cancel (h : a ≤ 0) (d : 0 ≤ D) (y : T.Rec 0 D)
    (hcan : (T.put h le_rfl).comp y ∈ T.can) :
    y ∈ T.can := by
  obtain ⟨z,hz,eq⟩ := T.retract h d hcan (fun r => by
    rw [AddMonoidHom.comp_apply,T.put_put, ← T.put_put h le_rfl le_rfl d,
      T.muted le_rfl (T.put le_rfl d _),map_zero])
  have : z = y := DFunLike.ext _ _ fun r => T.inj h (DFunLike.congr_fun eq r)
  rwa [← this]

lemma finish (e : At F x p h) (d : 1 ≤ D) (runs : T.Runs (D-a) C)
    (cost : C + (J-a)/2 ≤ J-a) : ∃ z : ℤ, z ≠ 0 ∧ z • x ∈ T.can := by
  obtain ⟨f,hf,dom,z,n,eq⟩ := e
  obtain ⟨w,wn,go⟩ := runs.same (by linarith) cost (by linarith) F.low (fun _ => trivial)
  obtain ⟨g,hg,s⟩ := go f hf dom
  refine ⟨w*((F.d-F.n)*z), mul_ne_zero wn (mul_ne_zero F.n₁ n),
    put_cancel h (by linarith) _ ?_⟩

  have rel : (T.put le_rfl p).comp (reduce F w f g) =
      (T.put h le_rfl).comp ((w*((F.d-F.n)*z)) • x) := by
    apply DFunLike.ext; intro r
    rw [AddMonoidHom.comp_apply, s.reduce dom p (by linarith) (by linarith), eq,
      AddMonoidHom.comp_apply, AddMonoidHom.smul_apply,map_zsmul,mul_smul,mul_smul]
  rw [← rel]
  exact T.put_mem le_rfl p (sub_mem (zsmul_mem hg _) (zsmul_mem (zsmul_mem hf _) _))

lemma advance (e : At F x p h) (d : 1 ≤ D) (runs : T.Runs 1 C)
    (depth : C + (D-a)/2 ≤ 0-a)
    {t : ℝ} (k : t ≤ 0) (ha : a ≤ t) (step : t ≤ a + 1) : At F x p k := by
  obtain ⟨f,hf,dom,z,n,eq⟩ := e
  obtain ⟨w,wn,go⟩ := runs.same (a := a) (J := J)
    (by linarith) (by linarith) (by linarith) F.low (fun _ => trivial)
  obtain ⟨g,hg,s⟩ := go f hf dom
  have hD : 0 ≤ D := by linarith
  have van r : T.put le_rfl (hD.trans p) (f (r * b.U)) = 0 := by
    rw [← T.put_put le_rfl hD le_rfl p,eq,map_zsmul,T.put_put,
      ← T.put_put h le_rfl le_rfl hD, T.muted le_rfl (T.put le_rfl hD _),
      map_zero,smul_zero]
  have vg := s.depth b.mono (b.mono.dom_all rfl f) p (hD.trans p)
    (h.trans hD) depth (fun r hr => (show r * b.U = r from hr) ▸ van r)

  have can : reduce F w f g ∈ T.can :=
    sub_mem (zsmul_mem hg _) (zsmul_mem (zsmul_mem hf _) _)
  obtain ⟨y,hy,rel⟩ := T.retract ha (k.trans (hD.trans p)) can (fun r => by
    rw [s.reduce dom _ ha step, ← T.put_put le_rfl k le_rfl (hD.trans p),
      van,map_zero,smul_zero,smul_zero])
  have rlx (r) : T.put ha le_rfl (y r) = F.d • g r - w • F.n • f r :=
    DFunLike.congr_fun rel r
  refine ⟨y,hy,?_, -(w*(F.n*z)), neg_ne_zero.mpr (mul_ne_zero wn (mul_ne_zero F.n₀ n)),
    fun r => ?_⟩
  · intro r hr
    apply T.inj ha
    rw [rlx,s.domain _ dom _ hr,dom _ hr]
    simp
  · apply T.inj ha
    rw [map_zsmul,T.put_put,T.put_put,
      ← T.put_put le_rfl p ha le_rfl, rlx,
      map_sub,map_zsmul,map_zsmul,map_zsmul,
      vg _ (b.mono_ok _), eq,smul_zero,zero_sub,neg_smul,mul_smul,mul_smul]


lemma reach (e : At F x p h) (d : 1 ≤ D) (runs : T.Runs 1 C)
    {t : ℝ} (k : t ≤ 0) (depth : C + (D-t)/2 ≤ 0-t) :
    At F x p k := by
  obtain ⟨n,hn⟩ := exists_nat_gt (t-a)
  induction n generalizing t with
  | zero => exact e.earlier (by simpa using hn.le)
  | succ n ih =>
    have depth' : C + (D-(t-1))/2 ≤ 0-(t-1) := by linarith
    exact advance (ih (by linarith) depth' (by push_cast at hn; linarith))
      d runs depth' k (by linarith) (by linarith)

lemma fold (loops : T.Loops) (F : b.Fold) (d : 1 ≤ D) (target : T.Target x) :
    ∃ z : ℤ, z ≠ 0 ∧ z • x ∈ T.can := by
  obtain ⟨C,hc,short⟩ := loops 1 le_rfl
  let t := -(2*C + D)
  have k : t ≤ 0 := by dsimp [t]; linarith
  obtain ⟨R,hr,long⟩ := loops (D-t) (by linarith)
  obtain ⟨a,h,e⟩ := start loops F d target (J := D + 2*R) (by linarith)
  exact finish (reach e d short k (by dsimp [t]; linarith)) d long (by linarith)

theorem project (loops : T.Loops) (cases : b.Flat ∨ Nonempty b.Fold)
    (d : 1 ≤ D) (target : T.Target x) :
    ∃ z : ℤ, z ≠ 0 ∧ z • x ∈ T.can :=
  cases.elim (fun f => flat loops f d target) (by rintro ⟨f⟩; exact fold loops f d target)

end Tape
end BSD.P4.Fax.Msg.Bind

end OAI.NumberTheory.BirchSwinnertonDyer
