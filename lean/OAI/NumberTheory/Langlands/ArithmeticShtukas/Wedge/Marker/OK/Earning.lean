module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Marker
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Sheet.AwardGrid
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.PiAbel
import OAI.CategoryTheory.Langlands.PiQLinear

/-!
# Local rewards

We show uniqueness by profile, covariance for positive scalings, and the
Awards conditions. It remains to transfer by closure across varying hearts.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Marker.OK
open _root_.CategoryTheory DG LatticeModifications Sheet
section

-- Avoid expensive elaborator projection unfolding on DG diagram endpoints
set_option backward.isDefEq.lazyProjDelta false

variable {G : DG.Graph} {T : Type} [SmallCategory T] [Preadditive T]
    [Linear ℚ T] {K : Shape} {p : Sheet G T} {r : Rees.Curtain T K}
    {v : Marker K} {k c : ℝ} (hv : v.OK k c)
    {q : Challenge G} (hq : q.OK)


include hv hq in
lemma agrees {M N : Metal} (m : M.Good) (n : N.Good) {u : ℝ}
    {x : G.Rep (Diag K M.C)} {y : G.Rep (Diag K N.C)}
    (h : Agrees u M x N y) :
    v.val N n (q.val y) = u • v.val M m (q.val x) := by
  obtain ⟨P,b,F,L,f,l,⟨e⟩⟩ := h
  rw [← hv.display M m P b F u f, ← one_smul ℝ (v.val N _ _),
    ← hv.display N n P b L 1 l]
  exact hv.iso P b
    ((hq.post _ (L.post K).exact y).some.symm ≪≫
      (hq.iso e.symm).some ≪≫ (hq.post _ (F.post K).exact x).some)

variable {H J : Heart} {X : p.Q.cat H.C}
    (hp : p.Clear r)

omit [Linear ℚ T] in
lemma reward_iso {Y : p.Q.cat H.C} {x}
    (hx : (v.recorder q p r).has H X x) (i : IsoA X Y) :
    (v.recorder q p r).has H Y x := by
  obtain ⟨A,u,a,w,d,h⟩ := hx
  exact ⟨A,u,a,w,d.iso i,h⟩

variable [BoardLaw]

include hv hq hp

lemma unique {Y : p.Q.cat J.C} (eq : p.Q.ranks X = p.Q.ranks Y)
    {x y} (hx : (v.recorder q p r).has H X x)
    (hy : (v.recorder q p r).has J Y y) : x = y := by
  obtain ⟨A,u,a,w,d,h⟩ := hx
  obtain ⟨B,t,b,w',d',h'⟩ := hy
  obtain ⟨M,m,z,f,g⟩ := BoardLaw.compare hp eq a b d d'
  have x₀ : x = v.val M m (q.val z) :=
    smul_right_injective _ a.pos.ne' (h.symm.trans (hv.agrees hq m a.metal f))
  have y₀ : y = v.val M m (q.val z) :=
    smul_right_injective _ b.pos.ne' (h'.symm.trans (hv.agrees hq m b.metal g))
  exact x₀.trans y₀.symm

variable [MintLaw] [MoritaLaw]

lemma any_mint {x} (hx : (v.recorder q p r).has H X x)
    {B : Mint H} {t} (b : B.Good t) :
    ∃ w, p.Draw r X B w ∧ v.val B.metal b.metal (q.val w) = t • x := by
  have : ∃ w, p.Draw r X B w := by
    obtain ⟨_,_,a,_,d,_⟩ := hx
    obtain ⟨_,m⟩ := MintLaw.rich H
    obtain ⟨_,d'⟩ := d.promote hp m a
    exact d'.release hp m b
  obtain ⟨w,d⟩ := this
  exact ⟨w,d, by
    rw [hv.unique hq hp rfl hx (v.record q p r b d), smul_inv_smul₀ b.pos.ne']⟩

lemma master {x} (hx : (v.recorder q p r).has H X x) :
    ∃ w, p.Draw r X H.mint w ∧ x = v.val H.mint.metal H.master.metal (q.val w) := by
  obtain ⟨w,d,e⟩ := hv.any_mint hq hp hx H.master.toGood
  exact ⟨w,d,by rw [e, one_smul]⟩

lemma move {x} (hx : (v.recorder q p r).has H X x)
    {F : AF H.C J.C} {s : ℝ} (t : F.Scales s) (pos : 0 < s) :
    (v.recorder q p r).has J (p.Q.map F X) (s • x) := by
  obtain ⟨w,d,e⟩ := hv.any_mint hq hp hx (stamp_good t pos J.master.toGood)
  exact ⟨J.mint,1,J.master.toGood,w,d,e.trans (mul_smul _ _ _)⟩

lemma awards (H : Heart) : Awards k c ((v.recorder q p r).has H) where
  k_nn := hv.k_nn
  c_nn := hv.c_nn
  unique hx hy := hv.unique hq hp rfl hx hy
  nn hx := by
    obtain ⟨_,_,rfl⟩ := hv.master hq hp hx
    exact hv.nn ..
  join hx hy := by
    obtain ⟨_,d,rfl⟩ := hv.master hq hp hx
    obtain ⟨_,e,rfl⟩ := hv.master hq hp hy
    obtain ⟨z,b,⟨i⟩⟩ := d.sum e hq
    refine ⟨_,_,H.master.toGood,z,b,?_⟩
    rw [one_smul, hv.iso _ _ i, hv.bip]
  step s _ _ hx hy := by
    obtain ⟨_,d,rfl⟩ := hv.master hq hp hx
    obtain ⟨_,e,rfl⟩ := hv.master hq hp hy
    obtain ⟨z,b,f,g,t⟩ := d.step e hq hp H.master.toGood s
    exact ⟨_, ⟨_,_,H.master.toGood,z,b,(one_smul ℝ _).symm⟩, hv.tri _ _ t⟩

end

section Product

private def nullMap (C D : Ac) : AF C D where
  obj _ := 0
  map _ := 0
  map_aid _ := (Mor.aid_zero _).symm
  map_seq _ _ := by simp
  map_add _ _ := by simp

private lemma null_exact (C D : Ac) [Abel C] [Abel D] : (nullMap C D).Exact := by
  intro _ _ _ _ _ _
  change ShortExactA (0 : Mor (0 : D) 0) (0 : Mor (0 : D) 0)
  exact {
    monic := fun _ _ _ => Subsingleton.elim ..
    epic := fun _ => ⟨0, Subsingleton.elim ..⟩
    exact := fun _ => ⟨fun _ => ⟨0, Subsingleton.elim ..⟩,fun _ => Subsingleton.elim ..⟩
  }

/-- Two abelian coefficient categories admit simultaneous embedding
with prescribed positive length scale. Only length and exactness matter. -/
private lemma paired (C : Bool → Ac.{0})
    [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, QLinear (C i)] {s : ℝ} (hs : 0 < s) :
    ∃ (E : Heart) (F : AF (C false) E.C) (G : AF (C true) E.C), F.Scales s ∧ G.Scales s := by
  let l := len (C false)
  let r := len (C true)
  let : Measured (Ac.pi C) :=
    { len := {
        toFun := fun X => s * (l (X false) + r (X true))
        zero := by change s * (l 0 + r 0) = 0; simp [l.zero,r.zero]
        nonneg := fun _ => mul_nonneg hs.le (add_nonneg (l.nonneg _) (r.nonneg _))
        add := by
          intro X Y Z f g h
          have t := (ShortExactA.pi_iff f g).mp h
          rw [l.add (t false), r.add (t true)]
          ring }
      faithful := by
        intro X hx
        have : l (X false) + r (X true) = 0 := (mul_eq_zero.mp hx).resolve_left hs.ne'
        obtain ⟨u,w⟩ := (add_eq_zero_iff_of_nonneg (l.nonneg _) (r.nonneg _)).mp this
        exact Mor.pi_ext fun
          | false => len_faithful _ _ u
          | true => len_faithful _ _ w }
  let F : ∀ i, AF (C false) (C i) := Bool.rec (.id _) (nullMap _ _)
  let G : ∀ i, AF (C true) (C i) := Bool.rec (nullMap _ _) (.id _)
  refine ⟨{ C := Ac.pi C }, AF.pi F, AF.pi G,
    ⟨AF.pi_exact ?_, ?_, hs.le⟩, ⟨AF.pi_exact ?_, ?_, hs.le⟩⟩
  · rintro (_|_)
    · exact (AF.scales_id _).exact
    · exact null_exact ..
  · intro X
    change s * (l X + r 0) = s * l X
    rw [r.zero, add_zero]
  · rintro (_|_)
    · exact null_exact ..
    · exact (AF.scales_id _).exact
  · intro X
    change s * (l 0 + r X) = s * r X
    rw [l.zero, zero_add]

private lemma pair_hearts (U V : Heart) {s : ℝ} (hs : 0 < s) :
    ∃ (E : Heart) (F : AF U.C E.C) (G : AF V.C E.C), F.Scales s ∧ G.Scales s :=
  paired (fun i => (Bool.rec (motive := fun _ => Heart) U V i).C) hs

end Product

variable {G : DG.Graph} {T : Type} [SmallCategory T] [Preadditive T]
    [Linear ℚ T] {K : Shape} {p : Sheet G T} {r : Rees.Curtain T K}
    {v : Marker K} {k c : ℝ} (hv : v.OK k c)
    {q : Challenge G} (hq : q.OK)

    (hp : p.Clear r)
    [BoardLaw] [MintLaw] [MoritaLaw]

include hv hq hp

lemma join {a b x y} (hx : (v.recorder q p r).owns a x)
    (hy : (v.recorder q p r).owns b y) :
    (v.recorder q p r).owns (a+b) (x+y) := by
  obtain ⟨U,X,u,rfl⟩ := hx
  obtain ⟨V,Y,w,rfl⟩ := hy
  obtain ⟨E,F,L,f,g⟩ := pair_hearts U V one_pos
  have u' := hv.move hq hp u f one_pos
  have w' := hv.move hq hp w g one_pos
  rw [one_smul] at u' w'
  refine ⟨E,_,(hv.awards hq hp E).join u' w', ?_⟩
  funext i
  rw [Pi.add_apply, p.Q.ranks_bip, p.Q.ranks_scales _ f, p.Q.ranks_scales _ g,
    one_mul, one_mul]

lemma scale {a x} (s : ℝ) (hs : 0 < s) (hx : (v.recorder q p r).owns a x) :
    (v.recorder q p r).owns (s • a) (s • x) := by
  obtain ⟨U,X,u,rfl⟩ := hx
  obtain ⟨E,_,_,f,_⟩ := pair_hearts U U hs
  exact ⟨E,_,hv.move hq hp u f hs, funext (p.Q.ranks_scales _ f)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Marker.OK
