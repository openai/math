module

public import OAI.NumberTheory.EllipticRank.ANG.Paint.Trim

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits Spectrum DeskTheory Wind
open scoped NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {P : Setup K S}
variable {α β A : Type} {p : Nat.Primes}
variable {ι : Type} [Fintype ι] {a : Chart S ι} {k : Sector ι}

variable {w : World S p α} {U : Set (Space ι)}
variable {F : Frame S}

abbrev iproj (w : World S p α) (F : Frame S) (U : Set F.M)
    (x : α → ℤ) := w.proj F U (fun u => (x u : Ainf p))

def Bare (w : World S p α) (F : Frame S) (U : Set F.M) (x : α → ℤ) : Prop :=
  iproj w F U x = 0

lemma bare_zero {U : Set F.M} : Bare w F U 0 := by
  unfold Bare iproj
  rw [show (fun u => ((0 : α → ℤ) u : Ainf p)) = 0 from funext fun _ => Int.cast_zero,map_zero]

lemma Bare.sub {U : Set F.M} {x y : α → ℤ}
    (h : Bare w F U x) (j : Bare w F U y) :
    Bare w F U (x-y) := by
  unfold Bare iproj at *
  rw [show (fun u => ((x-y) u : Ainf p)) = (fun u => (x u : Ainf p)) - (fun u => (y u : Ainf p))
    from funext fun _ => Int.cast_sub .., map_sub,h,j,sub_self]

lemma bare_form {U : Set F.M} [Finite A] {x : α → A → ℤ}
    (h : ∀ i, Bare w F U (fun u => x u i)) (φ : (A → ℤ) →+ ℤ) :
    Bare w F U (φ ∘ x) := by
  classical
  let := Fintype.ofFinite A
  have e : φ ∘ x = ∑ i : A, φ (Pi.single i 1) • (fun u => x u i) := by
    funext u
    simp only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply]
    calc φ (x u) = φ (∑ i : A, x u i • Pi.single i 1) := by
                      congr 1; ext; simp [Pi.single_apply]
         _ = _ := by simp only [map_sum,map_zsmul,smul_eq_mul,mul_comm]
  let M : AddSubgroup (α → ℤ) := {
    carrier := {x | Bare w F U x}
    zero_mem' := bare_zero
    add_mem' := fun {x y} hx hy => by simpa using Bare.sub hx (Bare.sub bare_zero hy)
    neg_mem' := fun {x} hx => by simpa using Bare.sub bare_zero hx }
  rw [e]
  exact M.sum_mem (fun i _ => M.zsmul_mem (h i) _)

lemma haze_form [Finite A] {x : α → A → ℤ}
    (h : ∀ i, HazeAt a k w (fun u => x u i)) (φ : (A → ℤ) →+ ℤ) :
    HazeAt a k w (φ ∘ x) :=
  fun U c b g => bare_form (fun i => h i U c b g) φ

lemma bare_form_oe {U : Set F.M} [Finite A] {x : α → A → ℤ}
    (h : ∀ i, Bare w F U (fun u => x u i)) (φ : (A → ℤ) →+ 𝓞 K) :
    w.M.oe F U (w.signal (φ ∘ x)) = 0 := by
  let B := Module.Free.chooseBasis ℤ (𝓞 K)
  apply Over.ext B
  intro i
  rw [Model.coord_oe,World.coord_signal,map_zero]
  exact bare_form h ((B.coord i).toAddMonoidHom.comp φ)

variable [IsGalois ℚ K] [PrismAPI]

-- As in `Tag.subcell` in OAI.NumberTheory.RankCircuits.W.Tag.
lemma oe_branch {v : FinEmb K p} {n}
    {M : Model S (Cp p)} {x : Over K (W p M.A)}
    (h : x ∈ W.branch v 0 ^ n) (U : Set F.M) :
    M.oe F U x ∈ W.branch v 0 ^ n := by
  obtain ⟨P,_⟩ := PrismAPI.fine v 0 1 one_pos
  let j : WPrism.Shift 0 := ⟨0,le_rfl⟩
  obtain ⟨z,hz⟩ := (P.mem_branch_self j n _).mp h
  apply (P.mem_branch_self j n _).mpr
  rw [hz, ← map_pow, P.overMap_eq, M.oe_scalar_mul]
  exact dvd_mul_right _ _

variable {x : α → A → ℤ} {y : α → ℤ} {l z : Sector ι} {δ : ℝ} {j : Band}

/-- Product by scalar integer signal. -/
abbrev mix (x : α → A → ℤ) (y : α → ℤ) := fun u i => x u i * y u

lemma pmix [Finite A] {φ : (A → ℤ) →+ 𝓞 K} {v : FinEmb K p} {n} {i : Band}
    (hw : w.Forward)
    (hx : ∀ d, HazeAt a k w (fun u => x u d)) (hy : HazeAt a l w y)
    (tx : w.Tag (frame a) ((frame a).slab i) v n (φ ∘ x))
    (h : Grazes k l z δ) (s : Shim δ i j)
    (cell : IsCell U) (band : U ⊆ (frame a).slab j)
    (inCone : ∀ q ∈ U, mom ι q ∈ z.cone) :
    w.Tag (frame a) U v n (φ ∘ mix x y) := by
  unfold World.Tag
  have e : w.M.oe (frame a) U (w.signal (φ ∘ mix x y)) =
      w.M.oe (frame a) U (Over.ofL K (sig w y) *
        w.M.oe (frame a) ((frame a).slab i) (w.signal (φ ∘ x))) := by
    let B := Module.Free.chooseBasis ℤ (𝓞 K)
    apply Over.ext B
    intro d
    rw [Model.coord_oe,World.coord_signal,Model.coord_oe,
      Over.coord_ofL_mul,Model.coord_oe,World.coord_signal]
    let f := (B.coord d).toAddMonoidHom.comp φ
    change w.M.wact.e (frame a) U (sig w (f ∘ mix x y)) = _
    rw [mul_comm, show sig w (f ∘ mix x y) = sig w (f ∘ x) * sig w y from ?_]
    · exact trim_signal hw (haze_form hx f) hy h s cell band inCone
    unfold sig
    rw [← map_mul]
    apply congrArg
    funext u
    rw [Pi.mul_apply,Function.comp_apply, show mix x y u = y u • x u by ext d; simp [mix,mul_comm],
        map_zsmul, smul_eq_mul, Int.cast_mul,mul_comm,Function.comp_apply]
  rw [e]
  exact oe_branch (Ideal.mul_mem_left _ _ tx) _

omit [NumberField K] [IsGalois ℚ K] [PrismAPI] in
lemma shim_inside {c : Stripe K A} {r : ℝ}
    (ij : SKU.In c (r+2*δ) j) (hn : 0 ≤ δ) (hs : δ ≤ 1/2) :
    ∃ i, SKU.In c r i ∧ Shim δ i j := by
  have e : 1 ≤ (1-δ)*Real.exp (2*δ) := calc
    1 ≤ (1-δ)*(2*δ+1) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)
  have m := mul_pos c.band.pos (Real.exp_pos r)
  have l : c.band.a * Real.exp r < (1-δ)*j.a := calc
    _ ≤ (c.band.a * Real.exp r)*((1-δ)*Real.exp (2*δ)) := le_mul_of_one_le_right m.le e
    _ = (1-δ)*(c.band.a * Real.exp (r+2*δ)) := by rw [Real.exp_add]; ring
    _ < _ := mul_lt_mul_of_pos_left ij.1 (by linarith)
  obtain ⟨a,u,v⟩ := exists_between l
  obtain ⟨b,p,q⟩ := exists_between ij.2
  have lt := v.trans ((mul_le_of_le_one_left j.pos.le (by linarith : 1-δ ≤ 1)).trans_lt (j.lt.trans p))
  exact ⟨⟨a,b,m.trans u,lt⟩, ⟨u,q⟩, ⟨by linarith,v,p⟩⟩

def Inky (a : Chart S ι) (z : Sector ι) (T : SKU K A) (trim : ℝ) (d : Desk P α)
    (x : α → A → ℤ) : Prop :=
  ∀ v, ∀ c ∈ T.stripes, ∀ j, SKU.In c trim j →
    ∀ U : Set (Space ι), IsCell U → U ⊆ (frame a).slab j →
    (∀ q ∈ U, mom ι q ∈ z.cone) →
      (d.world v).Tag (frame a) U (v.2.comp c.emb) c.m (c.form ∘ x)

lemma pmix_inky [Finite A] {T : SKU K A} {r : ℝ} {d : Desk P α}
    (hw : ∀ v, (d.world v).Forward)
    (hx : Lit a k T r d x) (hy : Haze a l d y)
    (h : Grazes k l z δ) (hn : 0 ≤ δ) (hs : δ ≤ 1/2) :
    Inky a z T (r+2*δ) d (mix x y) := by
  intro v c m j ij U cell band g
  obtain ⟨i,ii,s⟩ := shim_inside ij hn hs
  exact pmix (hw v) (fun u => hx.2 u v) (hy v) (hx.1 v c m _ i ii) h s cell band g

end OAI.NumberTheory.EllipticRank.ANG
