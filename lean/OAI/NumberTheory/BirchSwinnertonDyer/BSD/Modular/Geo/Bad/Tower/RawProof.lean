module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad.OnSheet

/-!
# Raw local criteria from tower markings

See [Results](../../Results.lean) for how these calculations apply to
Kummer classes at spherical, Iwahori and full level.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
open BSD.Common

namespace Tower
open Sheet

variable {B : Type} [CommRing B] {q : Nat.Primes} {E : GS B} {T : B}
    {F : Type} [CommRing F] [Algebra ℂ F] {t : Tower q E T F}
    {x : kq q} {ξ : B →+* Sheet q}

variable {K K' : Type} [Field K] [Field K'] {α : Sheet q →+* K} {β : Sheet q →+* K'}
    {φ ψ : F →+* K}

private lemma compat (hx : ξ T = spot x) (h : φ t.coord = α (spot x)) :
    φ.comp t.b = α.comp ξ :=
  t.single _ _ (by rw [RingHom.comp_apply,RingHom.comp_apply,hx]; exact h)

private lemma tri (hp : φ.comp t.b = α.comp ξ) {i : K →+* K'} (hi : i.comp α = β) :
    (i.comp φ).comp t.b = β.comp ξ :=
  ringHom_triangle hp (by rw [← RingHom.comp_assoc,hi])

private lemma side (ξ : B →+* Sheet q) {i : K →+* K'} (hi : i.comp α = β) :
    i.comp (α.comp ξ) = β.comp ξ := by rw [← RingHom.comp_assoc,hi]

private lemma tame_bijective (t : Tower q E T F) (α : Sheet q →+* K) (ξ : B →+* Sheet q) :
    Function.Bijective ((E.tors t.n).map α (f := ξ) rfl) :=
  rigid (t.dim.bc ξ) t.pos t.away α

private lemma tame_eq (t : Tower q E T F)
    {i j : K →+* K'} (hi : i.comp α = β) (hj : j.comp α = β)
    (P : (E.tors t.n).pt (α.comp ξ)) :
    (E.tors t.n).map i (side ξ hi) P = (E.tors t.n).map j (side ξ hj) P := by
  obtain ⟨P,rfl⟩ := (tame_bijective t α ξ).2 P
  rw [GS.map_map,GS.map_map]
  exact GS.map_congr _ (hi.trans hj.symm) P

private lemma nt_fixed (hp : φ.comp t.b = α.comp ξ)
    {g : K →+* K} (hg : g.comp α = α) (m) :
    t.nt (tri hp hg) m = t.nt hp m := by
  rw [← t.nt_map hp g (side ξ hg)]
  exact (tame_eq t (j := .id K) hg rfl _).trans (GS.map_id ..)

private lemma qt_nat (hp : φ.comp t.b = α.comp ξ)
    {i : K →+* K'} (hi : i.comp α = β) (r) :
    t.qt (tri hp hi) r = ((E.bc ξ).tors q).map i hi (t.qt hp r) :=
  (t.qt_map hp i (side ξ hi) r).symm

private lemma ord_key {u : K}
    (hu : u = 0 ∨ ∃ d : OrdForm q, d.f.eval₂ α u = 0)
    (hc : Control φ α u) :
    Control φ α 0 ∨ ∃ (d : OrdForm q) (y : K), d.f.eval₂ α y = 0 ∧ Control φ α y := by
  rcases hu with rfl|⟨d,hd⟩
  · exact .inl hc
  · exact .inr ⟨_,_,hd,hc⟩

theorem ordinary (t : Tower q E T F)
    (hx : ξ T = spot x) (h : Obstruct (E.bc ξ)) (ho : ¬ SS (E.bc ξ)) :
    Ordinary t.coord x := by
  intro K _ _ φ α he
  have hp := compat hx he
  obtain ⟨z,hz,hfix⟩ := low (t.dim.bc ξ) h ho α (φ.comp (algebraMap ℂ F)) (t.qt hp)
  apply ord_key hz
  intro g hg hc
  rw [t.equal_iff (tri hp hg) hp hc,and_iff_right (nt_fixed hp hg),
    ← (hfix g hg (RingHom.ext hc)).1]
  simp only [qt_nat hp hg]

private lemma frame_test [IsAlgClosed K'] (hp : φ.comp t.b = α.comp ξ)
    {i j : K →+* K'} (hi : i.comp α = β) (hj : j.comp α = β)
    {op : F →+* F} {g : HQ q} (hd : t.Operator op g)
    (hc : Agrees (i.comp (φ.comp op)) (j.comp φ))
    (P : High ((E.bc ξ).tors q)) :
    i.comp (φ.comp op) = j.comp φ ↔
      ∀ r, i (P.z α (t.qt hp (back g r))) = j (P.z α (t.qt hp r)) := by
  rw [← RingHom.comp_assoc,
    t.equal_iff (ringHom_triangle hd.compat (tri hp hi)) (tri hp hj) hc]
  simp only [hd.nt (tri hp hi),hd.qt (tri hp hi)]
  rw [and_iff_right (fun m =>
    (t.nt_map hp i (side ξ hi) m).symm.trans
      ((tame_eq t hi hj _).trans (t.nt_map hp j (side ξ hj) m)))]
  refine forall_congr' fun r => ?_
  rw [qt_nat hp hi,qt_nat hp hj,← P.map i hi,← P.map j hj,(P.injective β).eq_iff]

private lemma qt_ne (hp : φ.comp t.b = α.comp ξ)
    {r} (hr : r ≠ 0) : t.qt hp r ≠ 0 :=
  fun he => hr (t.qt_injective hp (he.trans (map_zero _).symm))

theorem full (t : Tower q E T F)
    (hx : ξ T = spot x) (h : Obstruct (E.bc ξ)) (ss : SS (E.bc ξ))
    {R} (hop : ∀ op g, R op g → t.Operator op g) : Full t.coord x R := by
  obtain ⟨P⟩ := high (t.dim.bc ξ) h ss
  intro K _ φ α he
  have hp := compat hx he
  refine ⟨{
    d := P.d
    z := fun r => P.z α (t.qt hp r)
    injective := (P.injective α).comp (t.qt_injective hp)
    zero := by rw [map_zero]; exact P.zero α
    root := fun hr => P.root _ _ (qt_ne hp hr)
    aligned := ?_
    integral := ?_
    test := ?_
  }⟩
  · intro r a ha
    refine ((P.line α _ _).mpr ⟨Units.mk0 a ha,?_⟩).symm
    rw [← row_smul,map_nsmul]
    rfl
  · intro O _ _ i hi β hb r s hr hs
    rw [map_add]
    exact P.integral α i hi β hb _ _ hr hs
  · intro W _ _ i j op g hr hi hc
    apply frame_test hp hi rfl _ hc P
    rcases hr with hr|⟨rfl,rfl⟩
    · exact hop _ _ hr
    · exact t.operator_id

variable {L : Type} [CommRing L] [Algebra ℂ L] {i : L →ₐ[ℂ] F} {u : L}

private lemma below_compat {D} (s : t.Below D i u)
    (hx : ξ T = spot x) (h : φ.comp i.toRingHom u = α (spot x)) :
    φ.comp t.b = α.comp ξ :=
  compat hx (by rw [← s.coord]; exact h)

theorem Below.plain (s : t.Below AllRows i u) (hx : ξ T = spot x) :
    Plain u x := by
  intro K _ _ f α he
  obtain ⟨φ,rfl⟩ := s.lift f
  have hp := below_compat s hx he
  intro g hg hc
  have hc' := (agrees_comp (g.comp φ) φ i).mp hc
  exact iff_of_true ((s.allRows (tri hp hg) hp hc').mpr (nt_fixed hp hg)) (map_zero g)

theorem Below.ordinary (s : t.Below Upper i u)
    (hx : ξ T = spot x) (h : Obstruct (E.bc ξ)) (ho : ¬ SS (E.bc ξ)) :
    Ordinary u x := by
  intro K _ _ f α he
  obtain ⟨φ,rfl⟩ := s.lift f
  have hp := below_compat s hx he
  obtain ⟨z,hz,hfix⟩ := low (t.dim.bc ξ) h ho α (φ.comp (algebraMap ℂ F))
    (fun _ : Unit => t.qt hp lastRow)
  apply ord_key hz
  intro g hg hc
  have hc' := (agrees_comp (g.comp φ) φ i).mp hc
  obtain ⟨ha,hb⟩ := hfix g hg (RingHom.ext hc')
  rw [← RingHom.comp_assoc,s.upper (tri hp hg) hp hc',and_iff_right (nt_fixed hp hg),
    qt_nat hp hg, ← ha]
  exact (hb _).trans (forall_const _).symm

/-- Residue operation for fourth Frobenius. -/
abbrev fourth (q : Nat.Primes) : kq q →+* kq q :=
  MulSemiringAction.toRingHom _ _ (Fq q ^ 4)

structure CenterScale (t : Tower q E T F) (v : B →+* kq q) (z : ℤ) : Prop where
  compat : (fourth q).comp v = v
  scale : ∀ P, (E.tors t.n).map _ compat P = z • P

namespace CenterScale

variable {z : ℤ} (h : t.CenterScale ((center q).comp ξ) z)
include h

private lemma fixed (hx : ξ T = spot x) : Fq q ^ 4 • x = x := by
  have := DFunLike.congr_fun h.compat T
  rw [RingHom.comp_apply,RingHom.comp_apply,hx,center_spot] at this
  exact this

private lemma sheet (hx : ξ T = spot x) : (gal (Fq q ^ 4)).comp ξ = ξ := by
  let j := algebraMap (Sheet q) (FractionRing (Sheet q))
  have he : j.comp ((gal (Fq q ^ 4)).comp ξ) = j.comp ξ :=
    t.single _ _ (by simp [RingHom.comp_apply,hx,gal_spot,fixed h hx])
  ext b
  exact IsFractionRing.injective _ (FractionRing (Sheet q)) (DFunLike.congr_fun he b)

private lemma lift (hx : ξ T = spot x) (P : (E.tors t.n).pt ξ) :
    (E.tors t.n).map _ (sheet h hx) P = z • P := by
  apply (tame_bijective t (center q) ξ).1
  rw [map_zsmul,← h.scale, GS.map_map, GS.map_map]
  exact GS.map_congr _ (RingHom.ext fun _ => center_gal ..) P

private lemma twist (hx : ξ T = spot x)
    (hp : φ.comp t.b = α.comp ξ)
    {a : F →+* F} (ha : t.Scaling a z)
    (g : K ≃+* K) (hg : g.toRingHom.comp α = α.comp (gal (Fq q ^ 4))) :
    ∃ (ψ : F →+* K) (hq : ψ.comp t.b = α.comp ξ),
      g.toRingHom.comp ψ = φ.comp a ∧ ∀ m, t.nt hq m = t.nt hp m := by
  have hg' : g.toRingHom.comp (α.comp ξ) = α.comp ξ := by
    rw [← RingHom.comp_assoc,hg,RingHom.comp_assoc,sheet h hx]
  have hinv : g.symm.toRingHom.comp (α.comp ξ) = α.comp ξ := by
    nth_rw 1 [← hg']
    exact RingHom.ext fun _ => g.symm_apply_apply _
  have act (Q : (E.tors t.n).pt (α.comp ξ)) :
      (E.tors t.n).map _ hg' Q = z • Q := by
    obtain ⟨P,rfl⟩ := (tame_bijective t α ξ).2 Q
    rw [← map_zsmul, ← lift h hx, GS.map_map, GS.map_map]
    exact GS.map_congr _ hg _
  have hpa := ringHom_triangle ha.compat hp
  refine ⟨_,ringHom_triangle hpa hinv, RingHom.ext fun _ => g.apply_symm_apply _, fun m => ?_⟩
  rw [← t.nt_map hpa _ hinv, ha.nt hp, ← act, GS.map_map]
  exact (GS.map_congr _ (j := .id K) (RingHom.ext fun _ => g.symm_apply_apply _) _).trans
    (GS.map_id ..)

end CenterScale

private lemma compare_line [IsAlgClosed K]
    (s : t.Below Upper i u) (P : High ((E.bc ξ).tors q))
    (hp : φ.comp t.b = α.comp ξ) (hq : ψ.comp t.b = α.comp ξ)
    (hc : Agrees (φ.comp i.toRingHom) (ψ.comp i.toRingHom))
    (hn : ∀ m, t.nt hq m = t.nt hp m)
    (g : K →+* K) (hg : g.comp α = α)
    (hc' : Agrees (g.comp (φ.comp i.toRingHom)) (φ.comp i.toRingHom)) :
    g.comp (φ.comp i.toRingHom) = ψ.comp i.toRingHom ↔
      g ((P.z α (t.qt hp lastRow))^(q.val-1)) = (P.z α (t.qt hq lastRow))^(q.val-1) := by
  have hcg : Agrees (g.comp φ) ψ :=
    (agrees_comp _ _ i).mp fun c => (hc' c).trans (hc c)
  rw [← RingHom.comp_assoc,s.upper (tri hp hg) hq hcg,
    and_iff_right (fun m => (nt_fixed hp hg m).trans (hn m).symm),
    qt_nat hp hg,map_pow, ← P.map g hg,P.line]

theorem Below.line (s : t.Below Upper i u)
    (hx : ξ T = spot x) (h : Obstruct (E.bc ξ)) (ss : SS (E.bc ξ))
    {z : ℤ} (hs : t.CenterScale ((center q).comp ξ) z)
    {a : F →+* F} (ha : t.Scaling a z)
    {op : L →+* L} (hop : a.comp i.toRingHom = i.toRingHom.comp op) :
    Line u x op := by
  obtain ⟨P⟩ := high (t.dim.bc ξ) h ss
  refine ⟨CenterScale.fixed hs hx, ?_⟩
  intro K _ _ f α he
  obtain ⟨φ,rfl⟩ := s.lift f
  have hp := below_compat s hx he
  refine ⟨{
    d := P.d
    y := (P.z α (t.qt hp lastRow))^(q.val-1)
    root := P.root α _ (qt_ne hp last_ne_zero)
    control := compare_line s P hp hp (fun _ => rfl) (fun _ => rfl)
    frob := ?_
  }⟩
  intro g hg hc
  obtain ⟨ψ,hq,eq,hn⟩ := CenterScale.twist hs hx hp ha g hg
  have eq' : g.toRingHom.comp (ψ.comp i.toRingHom) = (φ.comp i.toRingHom).comp op := by
    rw [← RingHom.comp_assoc,eq,RingHom.comp_assoc,hop,RingHom.comp_assoc]
  rw [← eq'] at hc
  have hc' : Agrees (φ.comp i.toRingHom) (ψ.comp i.toRingHom) :=
    fun c => g.injective (hc c)
  exact ⟨_, P.root α _ (qt_ne hq last_ne_zero), fun k hk hck hy => by
    rw [(compare_line s P hp hq hc' hn k hk hck).mpr hy,eq']⟩

end Tower
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Bad
