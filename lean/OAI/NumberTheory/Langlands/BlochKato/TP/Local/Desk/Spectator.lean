module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Dry
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.ReadBeam
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Braid

/-! # With another needle as spectator -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk


variable (D : Desk) (p q : Needle)

/-- Braid with a spectator gap. -/
abbrev screen := braid p.x (D.div p) ((D.div q).change Prod.fst)

private theorem tariff_base {F : RShape D} (hf : F.Regular) :
    Tariff (F.change Prod.snd) q.i q.f ((q.n:ℝ) • D.rod q) ((q.n:ℝ),0) :=
  Tariff.change hf Shape.rate_snd ⟨q.np.le,le_rfl⟩
    ((Tariff.base hf q.i q.int).mono hf (D.bill_rod q))

theorem tariff_screen :
    Tariff (D.screen p q) q.i q.f ((q.n:ℝ) • D.rod q) ((q.n:ℝ),0) := by
  have hd := D.div_regular p
  have he := D.div_regular q
  have hl := D.low_regular p.x
  rw [← zero_add (0:ℝ)]
  exact (tariff_base D q hl).joint (hl.change Shape.rate_snd)
    ((hd.change Shape.rate_snd).meet (he.change Shape.rate_fst))
    le_rfl le_rfl ((tariff_base D q hd).meet
      (Tariff.change he Shape.rate_fst ⟨q.np.le,le_rfl⟩ (D.tariff_div q)))

theorem screen_base (I a c w) :
    panel ((D.low p.x).triangle (D.div p)) I a c w ≤
      panel (D.screen p q) I a c (0,w) := by
  intro v hv
  refine ⟨hv.1,?_⟩
  rintro J hj d ⟨s,t⟩ hd ht
  have hs : s⁺ = 0 := posPart_eq_zero.mpr ((ht _ J.lo_mem).1.trans (posPart_zero ..).le)
  have h := hv.2 J hj d t hd (fun _ hr => (ht _ hr).2)
  rw [screen,braid,Shape.joint_level]
  rw [Shape.triangle_level] at h
  simp only [Shape.change_level,Shape.meet_level]
  change _ ∈ tri (fun i => (D.low p.x).level J d i⁺)
    (fun j => (D.div p).level J d j⁺ ⊓ (D.div q).level J d s⁺) t
  rw [hs,(D.div_regular q).zero]
  refine SetLike.le_def.mp (tri_mono (fun i hi => by rw [posPart_of_nonneg hi]) (fun j hj => ?_) le_rfl) h
  rw [posPart_of_nonneg hj,← (D.div_regular p).zero]
  exact le_inf le_rfl ((D.div_regular p).mono le_rfl le_rfl hj)

/-- Marker x is not involved in q. -/
structure Out (x : Q) (q : Needle) : Prop where
  ne : x ≠ q.x
  free : D.hi x (D.dress q.i q.z) = 0

variable {p q} {x : Q}

theorem out_stamp {y} (hne : x ≠ y) (a) : D.Out x (stamp y a) :=
  ⟨hne,by rw [stamp_z,D.dress_C,map_zero]⟩

theorem out_latch {g : Latch} (hx : x ≠ g.x) (hy : x ≠ g.y) : D.Out x g.needle :=
  ⟨hx,le_antisymm ((D.hi_mono x (D.dress_tail g)).trans (by simp [Ne.symm hy]))
    ((map_zero (D.hi x)).ge.trans (D.hi_mono x (D.dress_nonneg ..)))⟩

variable {D}

theorem Out.dust (h : D.Out x q) : D.hi x (D.dust q) = 0 := by
  rw [Desk.dust,map_smul,map_add,h.free]; simp

theorem Out.waste (h : D.Out x q) : D.hi x (D.waste q) = 0 := by
  simp [Desk.waste,h.dust]

theorem Out.wids (h : D.Out x q) :
    D.wid x (D.rod q) = 0 ∧ D.wid x (D.waste q) = 0 := by
  simp [wid_eq,h.waste,rod,h.ne.symm,h.dust]

variable {a c : D.U} {t u w : ℝ}

/-- Priorise the spectator gap during the read. -/
theorem screen_panel {I : Band} (hi : I.Pos) (hf : (D.screen p q).Regular)
    (ho : D.Out p.x q)
    (hp : D.Plate p.x a) (hq : D.Plate q.x a)
    (hw : D.wid p.x c = w) (hw' : 0 ≤ w)
    (hu : D.wid q.x c = u) (ht : 0 ≤ t) :
    panel (D.div q) I a c t ≤ panel (D.screen p q) I a
      (c + u • D.waste q + w • D.waste p) (t,w) := by
  intro v hv
  obtain ⟨z,hz,rfl⟩ := mem_divImage.mp (panel_div_bleed hi hq ht hu hv)
  have he : D.wid p.x (c + u • D.waste q - t • D.rod q) = w := by
    simp [hw,ho.wids]
  have hr := D.screen_base p q _ _ _ _ (read_triangle hi hp he hw' le_rfl hz)
  have hm := (D.tariff_screen p q).panel_mul hf hi (div_nonneg ht q.np.le) hr
  rw [smul_smul,div_mul_cancel₀ _ q.np.ne',← add_assoc,add_sub_cancel,
    show (t/q.n) • ((q.n:ℝ),(0:ℝ)) + (0,w) = (t,w) by
      ext <;> simp [div_mul_cancel₀ _ q.np.ne']] at hm
  exact hm

theorem plate_pair (D : Desk) {x y} (h : x ≠ y) :
    ∃ a, D.Plate x a ∧ D.Plate y a :=
  ⟨(-D.ref x) • D.top x + (-D.ref y) • D.top y,
    ⟨by simp [h.symm], by simp⟩, ⟨by simp [h], by simp⟩⟩

theorem screen_pulse {G : Type} [AddCommGroup G] {v : Pulse D.B G}
    (hf : Scene (D.screen p q)) (ho : D.Out p.x q)
    (hc : Dry c) (hv : v ∈ D.page c)
    (hw : D.span p.x c = w) (hw' : 0 ≤ w)
    (ht : 0 ≤ t) (hg : v ∈ D.gap q t) :
    ∃ d, Dry d ∧ D.span p.x d = w ∧ v ∈ (D.screen p q).pulse G d (t,w) := by
  refine ⟨c + D.span q.x c • D.waste q + w • D.waste p,
    (hc.add (.smul _ (.waste _))).add (.smul _ (.waste _)),
    by simp [span_add,hw,ho.wids],?_⟩
  obtain ⟨a,hp,hq⟩ := D.plate_pair ho.ne
  refine (feed_div (hc.div hv hg) (hc _).le ht hq.lo).into hf a ⟨ht,hw'⟩ ?_
  intro J hj
  rw [shot_fee,shot_fee]
  exact screen_panel hj hf.reg ho hp hq (hp.shot_wid hw J)
    (mul_nonneg J.lo_nonneg hw') (hq.shot_wid rfl J) (mul_nonneg J.lo_nonneg ht)

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
