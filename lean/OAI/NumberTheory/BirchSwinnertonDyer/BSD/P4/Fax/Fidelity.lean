module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Pass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FiTest

/-!
# Fidelity down the towers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 Skip Log

section
variable {R : Realization} {X Y : Raw R.A}

lemma coherent_of_matrix (x : Signal R X Y)
    (e : ∀ p {m n} (h : m ≤ n), (x p m).matrix =
      (x p n).matrix.map (R.red (pow_dvd_pow p.val h))) : Coherent x :=
  fun p => P3.Viewport.synced_of_matrix _ _ (e p)
end


section
variable {A D E : Type} [Ring A] [Ring D] [Ring E] {X Y : Raw A}

private lemma cast_matrix (φ : A →+* D) (ψ : D →+* E) (ρ : A →+* E)
    (c : ψ.comp φ = ρ)
    (f : (Raw.baseChange φ).obj X ⟶ (Raw.baseChange φ).obj Y)
    (g : (Raw.baseChange ρ).obj X ⟶ (Raw.baseChange ρ).obj Y)
    {x y} (h : (Raw.baseChange ψ).map f ≫ eqToHom y = eqToHom x ≫ g) :
    g.matrix = f.matrix.map ψ := by
  cases c
  change (Raw.baseChange ψ).map f ≫ 𝟙 _ = 𝟙 _ ≫ g at h
  erw [Category.comp_id, Category.id_comp] at h
  cases h; rfl
end

variable {R : Realization} [R.World] {α I : Type} {b : Budget α} {B : α → AxBlock ℝ I}
  {U V : Seen R b B} {u : Boxed U} {v : Boxed V}

structure Tone (u : Boxed U) (t : Sonde R b B) {n} (h : n ≤ t.n) where
  lower : (Obj.change (t.sense.redOver h)).obj (U t) ⟶ U (t.power n)
  eqn : pulse u t ≫ₛ Skip.mk _ lower = pulse u (t.power n)


lemma Tone.path {t : Sonde R b B} {n} {h : n ≤ t.n}
    (k : Tone u t h) (r : Addr u) :
    Path (r.pt t) (r.pt (t.power n)) (Skip.mk _ k.lower)
      (t.sense.redOver h) :=
  (r.path t).drop (pulse_tight ..) (r.path _) k.eqn
    (@Vec.SamePush.eq _ _ _ _ _ _ _ _ (_) (_) (t.same_power h)) rfl


lemma faithful (r : Addr u) (s : Addr v) (f : U ⟶ V)
    (k : ∀ t : Sonde R b B, ∀ n, ∀ h : n ≤ t.n,
      ∃ (a : Tone u t h) (d : Tone v t h),
        (Obj.change (t.sense.redOver h)).map (f t) ≫ d.lower =
          a.lower ≫ f (t.power n))
    (i : α) : Coherent (r.signal s i f) := by
  apply coherent_of_matrix
  intro p m n h
  let t : Sonde R b B := .mk i p n
  obtain ⟨a,d,e⟩ := k t m h
  obtain ⟨_,l⟩ := a.path r
  obtain ⟨_,u⟩ := d.path s
  have cmp := l.send u (square_iff.mpr e)
  have z := congrArg (RawOver.forget _ |>.map) cmp
  erw [Functor.map_comp,Functor.map_comp,eqToHom_map,eqToHom_map] at z
  exact cast_matrix (R.reduce (p.val ^ n)) (R.red (pow_dvd_pow _ h)) (R.reduce (p.val ^ m)) (RingHom.ext (R.red_reduce _))
    (r.signal s i f p n) (r.signal s i f p m) z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
