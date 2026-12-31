module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Station.StationScene
public import OAI.NumberTheory.Langlands.BlochKato.Section.External

/-!
# External realization at a station
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

open ArithmeticIntersections.Packet

variable {C : Canopy} {D : DivSys} {O : Orchard C D}

namespace Station

variable {G : Grove O} {F : Fam D} (S : Station G F)

/-- If a crown is stable by restriction to every visible shifted free cavity,
it is the view of a family fixed under shifts. -/
theorem fixed_extension (z) (hz : z ∈ G.sub)
    (h : ∀ p, C.shift p z = z ⊓ C.shift p ⊤) :
    ∃ y, S.view y = z ∧ (∀ p, F.cut p y = y) ∧ y = ⨆ p, F.cut p (S.make z hz) := by
  let x := S.make z hz
  have hx : x ≤ F.scalar 0 := S.make_le ..
  have hv : S.view x = z := S.view_make ..
  have k p (hp : 0 ≤ p) : F.cut p x = x ⊓ F.cut p (F.scalar 0) := by
    apply S.eq_of_view ((F.cut_le hp x).trans hx) (inf_le_left.trans hx)
    rw [S.view_cut hp hx, S.view_inf, S.view_cut hp le_rfl, hv,
      S.view_scalar le_rfl, O.zero]
    exact h _
  refine ⟨_, ?_, ?_, rfl⟩
  · have dir : Directed (· ≤ ·) fun p => F.cut p x :=
      Antitone.directed_le fun _ _ h => F.cut_anti h x
    have view0 : S.view (F.scalar 0) = ⊤ :=
      (S.view_scalar le_rfl).trans O.zero
    have e : (⨆ p, F.cut p x) ⊓ F.scalar 0 = x := by
      apply le_antisymm
      · rw [iSup_inf_dir dir]
        refine iSup_le fun p => ?_
        obtain ⟨q,hqp,hq⟩ := exists_le_le p 0
        refine (inf_le_inf (F.cut_anti hqp _) le_rfl).trans ?_
        rw [← (F.cut (-q)).le_iff_le, OrderIso.map_inf,
          F.cut_neg_cut, k (-q) (neg_nonneg.mpr hq)]
      · refine le_inf ?_ hx
        exact le_iSup_of_le 0 (F.cut_zero x).symm.le
    rw [← e] at hv
    rwa [S.view_inf, view0, inf_top_eq] at hv
  · intro p
    rw [OrderIso.map_iSup]
    simp only [← F.cut_add]
    exact (Equiv.addLeft p).iSup_comp (g := fun q => F.cut q x)

variable [MulAction Sym C.Crown]
variable {E : Type} [CompleteLattice E] [Ranked E] [MulAction Sym E]

/-- Install the external coefficients on the fractional family lattice. -/
theorem external [Scene F] (hn : S.Nominal)
    (f : CompleteLatticeHom E C.Crown) (hinj : Function.Injective f)
    (hm : ∀ a, f a ∈ G.sub)
    (hs : ∀ p a, C.shift p (f a) = f a ⊓ C.shift p ⊤)
    (he : ∀ (g : Sym) a, f (g • a) = g • f a)
    (hl : ∀ x a, Apart x a → ∀ w, rk ((x ⊓ f a) w) = rk a * rk (x w)) :
    ∃ e : External F E, ∀ a, S.view (e.inc a) = f a := by
  let t a := S.make _ (hm a)
  have htv a : S.view (t a) = f a := S.view_make ..
  have htb a : t a ≤ F.scalar 0 := S.make_le ..
  choose e v cut fill using fun a => S.fixed_extension _ (hm a) (fun p => hs p a)
  have hom_sup (s : Set E) : e (sSup s) = sSup (e '' s) := by
    have ht : t (sSup s) = ⨆ a : s, t a := by
      apply S.eq_of_view (htb _) (iSup_le fun _ => htb _)
      rw [htv, S.view_iSup (fun _ => htb _), sSup_eq_iSup', map_iSup]
      simp only [htv]
    rw [sSup_image, iSup_subtype']
    simp_rw [fill]
    conv_lhs =>
      change ⨆ p, F.cut p (t (sSup s))
      rw [ht]; simp only [OrderIso.map_iSup]
    exact iSup_comm
  have hom_inf (s : Set E) : e (sInf s) = sInf (e '' s) := by
    rw [sInf_image, iInf_subtype']
    apply S.ext_family
    intro p
    rw [cut, OrderIso.map_iInf, S.view_iInf, v, sInf_eq_iInf', map_iInf]
    simp only [cut, v]
  let inc : CompleteLatticeHom E F := {
    toFun := e
    map_sSup' := hom_sup
    map_sInf' := hom_inf
  }
  refine ⟨⟨inc, ?_, ?_, fun _ _ => cut .., ?_⟩, v⟩
  · intro a b h; exact hinj (by rw [← v, ← v]; exact congrArg _ h)
  · intro g a
    change e (g • a) = g • e a
    apply S.ext_family
    intro p
    rw [cut, ← smul_cut, cut, hn, v, v, he]
  · intro w x a hx ha
    obtain ⟨p,hp⟩ := hx
    let q := -p
    have hq : F.cut q x ≤ F.scalar 0 := by
      rw [F.cut_le_iff, F.cut_scalar, add_zero]
      simpa [q] using hp
    have ah : Apart (S.view (F.cut q x)) a := by
      obtain ⟨s,r,ls,lr,hx',ha',d⟩ := ha
      refine ⟨s,r,ls,lr,S.supports hn ?_,ha',d⟩
      intro g hg
      rw [smul_cut, hx' g hg]
    change F.ell w (x ⊓ e a) ⊥ = _
    rw [← F.ell_cut_add w q x, ← F.ell_cut_add w q (x ⊓ _),
      OrderIso.map_bot, OrderIso.map_inf, cut, S.length _ hq,
      S.length _ (inf_le_left.trans hq), S.view_inf, v, hl _ _ ah]
    exact ENNReal.ofReal_mul' (rk_nonneg _)

end Station

end OAI.NumberTheory.Langlands.BlochKato.Square
